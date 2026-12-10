Module: Assignment8

define abstract class <expr-c> (<object>)
end class <expr-c>;

//(struct numC ([n : Real]) #:transparent)
define class <num-c> (<expr-c>)
  //[n : Real]
  constant slot num-c-n, 

  //requires that each dylan object of this class be initialized with a keyword argument n: (e.g., (make(<num-c>, n: 5.0)))
  required-init-keyword: n:; 
end class <num-c>;

define class <str-c> (<expr-c>)
  constant slot str-c-s :: <string>, required-init-keyword: s:; 
end class <str-c>;

define class <id-c> (<expr-c>)
  constant slot id-c-name :: <symbol>, required-init-keyword: name:; 
end class <id-c>;

define class <if-c> (<expr-c>)
  constant slot if-c-test :: <expr-c>, required-init-keyword: test:;
  constant slot if-c-then :: <expr-c>, required-init-keyword: then:;
  constant slot if-c-else :: <expr-c>, required-init-keyword: else:;
  required-init-keyword: test:, then:, else:; 
end class <if-c>;

define class <lam-c> (<expr-c>)
  constant slot lam-c-params :: <list>, required-init-keyword: params:;
  constant slot lam-c-body :: <expr-c>, required-init-keyword: body:;
end class <lam-c>;

define class <app-c> (<expr-c>)
  constant slot app-c-fun :: <expr-c>, required-init-keyword: fun:;
  constant slot app-c-args :: <list>, required-init-keyword: args:;
end class <app-c>;

// values and environments
define class <clos-v> (<object>)
  constant slot clos-v-params :: <list>;
  constant slot clos-v-body :: <expr-c>;
  constant slot clos-v-env :: <env>;
end class <clos-v>;

define class <prim-v> (<object>)
  constant slot prim-v-name :: <symbol>; required-init-keyword: name:;
end class <prim-v>;

define class <drmg-binding> (<object>)
  constant slot drmg-binding-name :: <symbol>; required-init-keyword: name:;
  constant slot drmg-binding-value, required-init-keyword: value:;
end class <drmg-binding>;

//drmg-error a helper function that adds DRMG to every error message
define function drmg-error (where :: <symbol>, message :: <string>, program)
  error(make(<simple-error>,
              format-string("DRMG: %s: %s: %s", where, message, program),
              format-arguments: vector(where, message, program)));
end function drmg-error;

define function number-value? (value)
  instance?(value, <real>) | instance?(value, <drmg-fraction>)
end function number-value?;

define function numeric-add (left, right)
  left + right
end function numeric-add;

define function numeric-subtract (left, right)
  left - right
end function numeric-subtract;

define function numeric-multiply (left, right)
  left * right
end function numeric-multiply;

define function numeric-divide (left, right)
  if (right == 0)
    drmg-error(#"interp", "zero division error", list(left, right))
  else
    truncate/ (left right)
  end if;
end function numeric-divide;

define function less-than-eq? (left, right)
  left <= right
end function less-than-eq?;

define function numeric-equal? (left, right)
  left == right
end function numeric-equal?;

//env methods and primops

define function lookup (name :: <symbol>, env :: <env>)
  if (empty? (env))
    drmg-error(#"lookup", "unbound identifier", name)
  elseif (name == drmg-binding-name(head(env)))
    drmg-binding-value(head(env))
  else
    lookup(name, tail(env))
  end if;
end function lookup;

define function extend-env (names :: <list>, values :: <list>, env :: <env>)
  if (empty? (names) & empty? (values))
    env
  elseif (empty? (names) | empty? (values))
    drmg-error(#"extend-env", "mismatched names and values", list(names, values))
  else
    pair(make(<drmg-binding>, name: head(names), value: head(values)),
        extend-env(tail(names), tail(values), env))
  end if;
end function extend-env;

//two-real-args makes sure that the two arguments are real numbers
define function two-real-args (args)
  if (size(args) = 2 
        & number-value?(element(args, 0))
        & number-value?(element(args, 1)))
        values(element(args, 0), element(args, 1)) //values is used to return multiple values
  else
    drmg-error(#"interp", "primitive operators expect exactly two real arguments", args)
  end if;
end function two-real-args;

//value-equal checks if two values are equal, including numbers, strings and booleans
define function value-equal (left, right)
  if (number-value?(left) & number-value?(right))
    numeric-equal?(left, right)
  elseif (instance? (left, <string>) & instance? (right, <string>))
    left == right
  elseif (instance? (left, <boolean>) & instance? (right, <boolean>))
    left == right
  else
    false
  end if;
end function value-equal;

//natural-number? checks if a number is a natural number as a helper to substring interpreting 
define function natural-number? (value)
  instance?(value, <integer>) & value >= 0
end function natural-number?;

//user signaled error
define function user-error (value)
  error(make(<simple-error>,
              format-string("DRMG: user error: %s", value),
              format-arguments: vector(serialize(value))));
end function user-error;

