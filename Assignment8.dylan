Module: Assignment8

// abstract syntax tree
define abstract class <expr-c> (<object>)
end class <expr-c>;

// (struct numC ([n : Real]) #:transparent)
define class <num-c> (<expr-c>)
  // [n : Real]
  constant slot num-c-n, 

  // requires that each dylan object of this class be initialized with a keyword argument n: 
  // (e.g., (make(<num-c>, n: 5.0)))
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
define constant <env> = <list>;

define class <clos-v> (<object>)
  constant slot clos-v-params :: <list>, required-init-keyword: params:;
  constant slot clos-v-body :: <expr-c>, required-init-keyword: body:;
  constant slot clos-v-env :: <env>, required-init-keyword: env:;
end class <clos-v>;

define class <prim-v> (<object>)
  constant slot prim-v-name :: <symbol>, required-init-keyword: name:;
end class <prim-v>;

define class <drmg-binding> (<object>)
  constant slot drmg-binding-name :: <symbol>, required-init-keyword: name:;
  constant slot drmg-binding-value, required-init-keyword: value:;
end class <drmg-binding>;

// drmg-error a helper function that adds DRMG to every error message
define function drmg-error (where :: <symbol>, message :: <string>, program)
  error(make(<simple-error>,
              format-string: ("DRMG: %s: %s: %s"),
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
    truncate/ (left, right)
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

// value-equal checks if two values are equal, including numbers, strings and booleans
define function value-equal (left, right)
  if (number-value?(left) & number-value?(right))
    numeric-equal?(left, right)
  elseif (instance? (left, <string>) & instance? (right, <string>))
    left == right
  elseif (instance? (left, <boolean>) & instance? (right, <boolean>))
    left == right
  else
    #f
  end if;
end function value-equal;

//natural-number? checks if a number is a natural number as a helper to substring interpreting 
define function natural-number? (value)
  instance?(value, <integer>) & value >= 0
end function natural-number?;

// serialize
define function serialize (value) => (s :: <string>)
  if (instance?(value, <integer>))
    integer-to-string(value)
  elseif (value == #t)
    "true"
  elseif (value == #f)
    "false"
  elseif (instance? (value, <string>))
    concatenate("\"", value, "\"")
  elseif (instance?(value, <clos-v>))
    "#<procedure>"
  elseif (instance?(value, <prim-v>))
    "#<primop>"
  else
    "#<unknown>"
  end if
end function serialize;

// user signaled error
define function user-error (value)
  error(make(<simple-error>,
              format-string: ("DRMG: user error: %s"),
              format-arguments: vector(serialize(value))));
end function user-error;

//evaluates primitive operations
define function apply-prim (primitive :: <prim-v>, args :: <list>)
  let primitive-name = prim-v-name (primitive);
  if (primitive-name == #"+") //hash before quotes signals that a special symbol is being used in the string
    let (left, right) = two-real-args(args);
    numeric-add(left, right)
  elseif (primitive-name == #"-")
    let (left, right) = two-real-args(args);
    numeric-subtract(left, right)
  elseif (primitive-name == #"*")
    let (left, right) = two-real-args(args);
    numeric-multiply(left, right)
  elseif (primitive-name == #"/")
    let (left, right) = two-real-args(args);
    numeric-divide(left, right)
  elseif (primitive-name == #"<=")
    let (left, right) = two-real-args(args);
    less-than-eq?(left, right)
  elseif (primitive-name == #"=")
    let (left, right) = two-real-args(args);
    value-equal(left, right)
  else
    drmg-error(#"apply-prim", "unknown primitive operator", primitive-name)
  elseif (primitive-name == #"substring")
    if (size(args) = 3)
                   & instance?(element(args, 0), <string>)
                   & natural-number?(element(args, 1))
                   & natural-number?(element(args, 2))
      let(text) = element(args, 0);
      let(start) = element(args, 1);
      let(end) = element(args, 2);
      if (start > stop)
        drmg-error(#"apply-prim", "substring start index is greater than end index", args)
      elseif (end > size(text))
        drmg-error(#"apply-prim", "substring end index is greater than string length", args)
      elseif (start > size(text))
        drmg-error(#"apply-prim", "substring start index is greater than string length", args)
      else
        substring(text, start, end)
      end if
    else 
      drmg-error(#"apply-prim", "substring expects a string and two natural numbers", args)
    end if
  elseif (primitive-name == #"equal?")
    if (size(args) = 2)
      value-equal(element(args, 0), element(args, 1))
    else
      drmg-error(#"apply-prim", "equal? expects exactly two args", args)
    end if
  elseif (primitive-name == #"error")
    if (size(args) = 1)
      user-error(element(args, 0))
    else
      drmg-error(#"apply-prim", "error expects exactly one arg", args)
    end if
  else
    drmg-error(#"apply-prim", "unknown primitive operator", primitive-name)
  end if;
end function apply-prim;

/* 
interp should expect something like:
make(<app-c>,
     fun: make(<id-c>, name: #"*"),
     args: list(
       make(<num-c>, n: 3),
       make(<num-c>, n: 4)))

concrete syntax for the above would be:
(* 3 4)
*/

