-- Intro to computer-assisted proof

-- Booleans

{-

C-c C-l  -  load the file

C-C C-d  -  infer the type of an expression ("derive")

C-c C-n  -  evaluate an expression ("normalize")

C-c C-c  -  case split on a pattern variable

C-c C-space  - "give" the expression written into a hole

C-c C-,  -  show (simplified) goal and context of a hole

C-c C-.  -  show (simplified) goal and context of a hole 
            and the inferred type of the expression written into it

C-c C-a  -  "auto" 
-}

{-# OPTIONS --allow-unsolved-metas #-}

module Bool where

open import PropositionalEquality 

{-
  Bool is a datatype with two constructors true and false.

  They build a type consisting of two elements. 
-}

data Bool : Set where
  true : Bool
  false : Bool


{- → is entered as \-> or \to -}

{- 
A → B is the type of functions from A to B.
Functions from datatype are defined by pattern matching.
Patterns are expressions built of constructors and variables.
-}

not : Bool → Bool
not true = false
not false = true

{- ∧ is entered as \wedge -}

infixr 6 _∧_

{-
Bool → Bool → Bool is really Bool → (Bool → Bool) -- → associates to the right.

A two-place function is modelled as a one-place function taking the first argument 
and returning a one-place function that takes the second argument.
-}

_∧_ : Bool → Bool → Bool
{-
true ∧ true = true
true ∧ false = false
-}
true ∧ b = b 
false ∧ _ = false

{-
_ in the position of a pattern stands is for an unused parameter.
-}

{- ∧ is entered as \vee -}

infixr 5 _∨_

_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ true = true
false ∨ false = false 

{- ≡ is entered as \equiv or \== -}

{-
A proposition (a logical statement) is a type.
It consists of proofs of the proposition. 

So a proposition is true if the type is inhabited, it is false if it is empty.

A theorem is a function returning proofs.
Proving is the same activity as programming.
-}

not-invol : (b : Bool) → not (not b) ≡ b
not-invol true = refl
not-invol false = refl 


demorgan : (b : Bool) → (b' : Bool) → not (b ∧ b') ≡ not b ∨ not b'
demorgan true true = refl
demorgan true false = refl
demorgan false b' = refl








{-
ˡ is entered as \^l (and then choosing the correct option among several)
ʳ is entered as \^r (and then choosing the correct option among several)
-}

∧-identityˡ : (b : Bool) → true ∧ b ≡ b
{-
∧-identityˡ true = refl
∧-identityˡ false = refl 
-}
--∧-identityˡ b = refl {Bool} {b}
∧-identityˡ _ = refl 

∧-identityʳ : (b : Bool) → b ≡ b ∧ true
∧-identityʳ true = refl
∧-identityʳ false = refl

∧-assoc : (b b' b'' : Bool) →  (b ∧ b') ∧ b'' ≡ b ∧ (b' ∧ b'')
∧-assoc b b' b'' = {!!} 



∧-comm : (b b' : Bool) → b ∧ b' ≡ b' ∧ b
∧-comm true true = refl
∧-comm true false = refl
∧-comm false true = refl
∧-comm false false = refl 


∧-idemp : (b : Bool) → b ∧ b ≡ b
∧-idemp b = {!!} 

∧-zeroˡ : (b : Bool) → false ∧ b ≡ false
∧-zeroˡ b = {!!} 

∧-zeroʳ : (b : Bool) → false ≡ b ∧ false 
∧-zeroʳ b = {!!}


if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else _ = x
if false then _ else y = y 



if-equal-branches : {A : Set} → (b : Bool) → (x : A) →
                             if b then x else x ≡ x
if-equal-branches b x = {!!}


if-not : {A : Set} → (b : Bool) → (x y : A) →
                             if not b then x else y ≡ if b then y else x
if-not b x y = {!!}                              




-- equivalence, or deciding equality of Booleans

{- ↔ is entered as \leftrightarrow -}

infix 4 _↔_ 

_↔_ : Bool → Bool → Bool
true ↔ b' = b'
false ↔ b' = not b' 


infix 5 _xor_

_xor_ : Bool → Bool → Bool
true xor b' = not b'
false xor b' = b' 

