Module: Assignment8

// Status: interp, closures, all primitives, local (desugared), tests.
// No parser - test ASTs are built by hand with the mk- functions.

// ---------- AST ----------

define abstract class <expr-c> (<object>) end class;

define class <num-c> (<expr-c>)
  constant slot num-c-n :: <real>, required-init-keyword: n:;
end class;

define class <str-c> (<expr-c>)
  constant slot str-c-s :: <string>, required-init-keyword: s:;
end class;

define class <id-c> (<expr-c>)
  constant slot id-c-name :: <symbol>, required-init-keyword: name:;
end class;

define class <if-c> (<expr-c>)
  constant slot if-c-test :: <expr-c>, required-init-keyword: test:;
  constant slot if-c-then :: <expr-c>, required-init-keyword: then:;
  constant slot if-c-else :: <expr-c>, required-init-keyword: else:;
end class;

define class <lam-c> (<expr-c>)
  constant slot lam-c-params :: <list>, required-init-keyword: params:;
  constant slot lam-c-body :: <expr-c>, required-init-keyword: body:;
end class;

define class <app-c> (<expr-c>)
  constant slot app-c-fun :: <expr-c>, required-init-keyword: fun:;
  constant slot app-c-args :: <list>, required-init-keyword: args:;
end class;

// ---------- values + environments ----------
// numbers, strings, and booleans are just Dylan's own values

define constant <env> = <list>;

define class <clos-v> (<object>)
  constant slot clos-v-params :: <list>, required-init-keyword: params:;
  constant slot clos-v-body :: <expr-c>, required-init-keyword: body:;
  constant slot clos-v-env :: <env>, required-init-keyword: env:;
end class;

define class <prim-v> (<object>)
  constant slot prim-v-name :: <symbol>, required-init-keyword: name:;
end class;

define class <binding> (<object>)
  constant slot binding-name :: <symbol>, required-init-keyword: name:;
  constant slot binding-value, required-init-keyword: value:;
end class;

// ---------- helpers ----------

// every error message has to contain DRMG
define function drmg-error (where :: <symbol>, msg :: <string>, info)
  error("DRMG: %s: %s: %=", as(<string>, where), msg, info)
end;

define function serialize (v) => (s :: <string>)
  if (instance?(v, <integer>)) integer-to-string(v)
  elseif (instance?(v, <float>)) float-to-string(v)
  elseif (v == #t) "true"
  elseif (v == #f) "false"
  elseif (instance?(v, <string>)) concatenate("\"", v, "\"")
  elseif (instance?(v, <clos-v>)) "#<procedure>"
  elseif (instance?(v, <prim-v>)) "#<primop>"
  else "#<unknown>"
  end
end;

define function lookup (name :: <symbol>, env :: <env>)
  if (empty?(env))
    drmg-error(#"lookup", "unbound identifier", name)
  elseif (name == env.head.binding-name)
    env.head.binding-value
  else
    lookup(name, env.tail)
  end
end;

// adds params -> args in front of env, errors if the counts don't match
define function extend-env (names :: <list>, vals :: <list>, env :: <env>)
  if (size(names) ~= size(vals))
    drmg-error(#"interp", "wrong number of arguments", vals)
  else
    concatenate(map(method (n, v) make(<binding>, name: n, value: v) end,
                    names, vals),
                env)
  end
end;

// ---------- primitives ----------

define function check-arity (op :: <symbol>, args :: <list>, n :: <integer>)
  if (size(args) ~= n)
    drmg-error(op, "wrong number of arguments", args)
  end
end;

// runs a two-number operation like + or <=
define function num-op (f :: <function>, args :: <list>)
  if (size(args) = 2 & every?(rcurry(instance?, <real>), args))
    f(args.first, args.second)
  else
    drmg-error(#"interp", "expected two numbers", map(serialize, args))
  end
end;

define function divide (a, b)
  if (zero?(b))
    drmg-error(#"interp", "division by zero", list(a, b))
  elseif (instance?(a, <integer>) & instance?(b, <integer>) & zero?(modulo(a, b)))
    truncate/(a, b)
  else
    as(<double-float>, a) / b
  end
end;

// = compares values; == would compare pointers (like racket's eq?)
define function drmg-equal? (a, b) => (same? :: <boolean>)
  (instance?(a, <real>) & instance?(b, <real>) & a = b)
    | (instance?(a, <string>) & instance?(b, <string>) & a = b)
    | (instance?(a, <boolean>) & instance?(b, <boolean>) & a == b)
end;

define function natural? (x)
  instance?(x, <integer>) & x >= 0
end;

define function drmg-substring (args :: <list>)
  check-arity(#"substring", args, 3);
  let (s, start, stop) = values(args.first, args.second, args.third);
  if (~instance?(s, <string>) | ~natural?(start) | ~natural?(stop))
    drmg-error(#"substring", "expected a string and two naturals", args)
  elseif (start > stop | stop > size(s))
    drmg-error(#"substring", "index out of range", args)
  else
    copy-sequence(s, start: start, end: stop)
  end
end;

define function drmg-strlen (args :: <list>)
  check-arity(#"strlen", args, 1);
  if (instance?(args.first, <string>))
    size(args.first)
  else
    drmg-error(#"strlen", "expected a string", args)
  end
end;

define function apply-prim (name :: <symbol>, args :: <list>)
  select (name)
    #"+" => num-op(\+, args);
    #"-" => num-op(\-, args);
    #"*" => num-op(\*, args);
    #"/" => num-op(divide, args);
    #"<=" => num-op(\<=, args);
    #"substring" => drmg-substring(args);
    #"strlen" => drmg-strlen(args);
    #"equal?" =>
      check-arity(#"equal?", args, 2);
      drmg-equal?(args.first, args.second);
    #"error" =>
      check-arity(#"error", args, 1);
      error("DRMG: user-error: %s", serialize(args.first));
    otherwise =>
      drmg-error(#"interp", "unknown primitive", name);
  end
end;

// ---------- interp ----------
// one method per node type - Dylan picks the right one by the type of e

define generic interp (e :: <expr-c>, env :: <env>) => (v);

define method interp (e :: <num-c>, env :: <env>) => (v)
  e.num-c-n
end;

define method interp (e :: <str-c>, env :: <env>) => (v)
  e.str-c-s
end;

define method interp (e :: <id-c>, env :: <env>) => (v)
  lookup(e.id-c-name, env)
end;

define method interp (e :: <if-c>, env :: <env>) => (v)
  let test = interp(e.if-c-test, env);
  if (test == #t) interp(e.if-c-then, env)
  elseif (test == #f) interp(e.if-c-else, env)
  else drmg-error(#"interp", "if test must be a boolean", serialize(test))
  end
end;

define method interp (e :: <lam-c>, env :: <env>) => (v)
  make(<clos-v>, params: e.lam-c-params, body: e.lam-c-body, env: env)
end;

define method interp (e :: <app-c>, env :: <env>) => (v)
  let f = interp(e.app-c-fun, env);
  let args = map(rcurry(interp, env), e.app-c-args);
  if (instance?(f, <clos-v>))
    interp(f.clos-v-body, extend-env(f.clos-v-params, args, f.clos-v-env))
  elseif (instance?(f, <prim-v>))
    apply-prim(f.prim-v-name, args)
  else
    drmg-error(#"interp", "not a function", serialize(f))
  end
end;

define constant top-env :: <env>
  = concatenate(list(make(<binding>, name: #"true", value: #t),
                     make(<binding>, name: #"false", value: #f)),
                map(method (op) make(<binding>, name: op, value: make(<prim-v>, name: op)) end,
                    #(#"+", #"-", #"*", #"/", #"<=",
                      #"substring", #"strlen", #"equal?", #"error")));

define function top-interp (e :: <expr-c>) => (s :: <string>)
  serialize(interp(e, top-env))
end;

// ---------- building ASTs by hand (no parser) ----------

define function num (n) make(<num-c>, n: n) end;
define function str (s) make(<str-c>, s: s) end;
define function id (s) make(<id-c>, name: s) end;
define function if-expr (c, t, f) make(<if-c>, test: c, then: t, else: f) end;
define function lam (params, body) make(<lam-c>, params: params, body: body) end;
define function app (f, #rest args) make(<app-c>, fun: f, args: as(<list>, args)) end;

// {local [x = e1] [y = e2] in body}  ==>  {{% x y -> body} e1 e2}
define function local-expr (names :: <list>, vals :: <list>, body)
  make(<app-c>, fun: lam(names, body), args: vals)
end;

// ---------- tests ----------

define variable *passed* = 0;
define variable *failed* = 0;

define function check (name, actual, expected)
  if (actual = expected)
    *passed* := *passed* + 1;
    format-out("PASS %s\n", name)
  else
    *failed* := *failed* + 1;
    format-out("FAIL %s: got %s, expected %s\n", name, actual, expected)
  end
end;

// passes if thunk errors with a message containing expected
define function check-error (name, expected, thunk)
  block ()
    thunk();
    *failed* := *failed* + 1;
    format-out("FAIL %s: no error\n", name)
  exception (c :: <error>)
    if (subsequence-position(condition-to-string(c), expected))
      *passed* := *passed* + 1;
      format-out("PASS %s\n", name)
    else
      *failed* := *failed* + 1;
      format-out("FAIL %s: wrong error\n", name)
    end
  end
end;

define function main ()
  check("number", top-interp(num(42)), "42");
  check("string", top-interp(str("hi")), "\"hi\"");
  check("true", top-interp(id(#"true")), "true");
  check("primop", top-interp(id(#"+")), "#<primop>");
  check("procedure", top-interp(lam(#(#"x"), id(#"x"))), "#<procedure>");

  // {+ 2 {* 3 4}}
  check("arithmetic", top-interp(app(id(#"+"), num(2), app(id(#"*"), num(3), num(4)))), "14");
  // {/ 8 2}
  check("divide", top-interp(app(id(#"/"), num(8), num(2))), "4");
  // {if {<= 3 5} "yes" "no"}
  check("if", top-interp(if-expr(app(id(#"<="), num(3), num(5)), str("yes"), str("no"))), "\"yes\"");
  // {substring "hello" 1 4}
  check("substring", top-interp(app(id(#"substring"), str("hello"), num(1), num(4))), "\"ell\"");
  // {strlen "hello"}
  check("strlen", top-interp(app(id(#"strlen"), str("hello"))), "5");
  // {equal? "a" "a"} and {equal? + +}
  check("equal? strings", top-interp(app(id(#"equal?"), str("a"), str("a"))), "true");
  check("equal? primops", top-interp(app(id(#"equal?"), id(#"+"), id(#"+"))), "false");

  // {{{% x -> {% y -> {+ x y}}} 4} 5}
  check("closure",
        top-interp(app(app(lam(#(#"x"), lam(#(#"y"), app(id(#"+"), id(#"x"), id(#"y")))),
                           num(4)),
                       num(5))),
        "9");
  // {local [x = 10] [y = 20] in {+ x y}}
  check("local",
        top-interp(local-expr(#(#"x", #"y"), list(num(10), num(20)),
                              app(id(#"+"), id(#"x"), id(#"y")))),
        "30");
  // {local [+ = {% x y -> {- x y}}] in {+ 10 3}}
  check("shadow +",
        top-interp(local-expr(#(#"+"),
                              list(lam(#(#"x", #"y"), app(id(#"-"), id(#"x"), id(#"y")))),
                              app(id(#"+"), num(10), num(3)))),
        "7");

  check-error("unbound", "DRMG", method () top-interp(id(#"zzz")) end);
  check-error("divide by 0", "DRMG", method () top-interp(app(id(#"/"), num(1), num(0))) end);
  check-error("+ on string", "DRMG", method () top-interp(app(id(#"+"), str("x"), num(1))) end);
  check-error("if not bool", "DRMG", method () top-interp(if-expr(num(1), num(2), num(3))) end);
  check-error("call a number", "DRMG", method () top-interp(app(num(5), num(1))) end);
  check-error("wrong arity", "DRMG", method () top-interp(app(lam(#(#"x"), id(#"x")))) end);
  check-error("user error", "user-error", method () top-interp(app(id(#"error"), str("bad"))) end);

  format-out("%d passed, %d failed\n", *passed*, *failed*);
end;

main();