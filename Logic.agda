-- Intro to computer-assisted proof

-- Falsity, negation, decidability



{-# OPTIONS --allow-unsolved-metas #-}

module Logic where


{-

The big slogan: 

a statement is identified with the set of its proofs

falsity has no proofs, so we identify it with the empty set

-}

-- Empty set / canonically false statement

{- ⊥ is entered as \bot -}

data ⊥ : Set where

-- the function from the empty set to any other / falsity implies anything
-- () is "impossible pattern"

⊥-elim : {P : Set} → ⊥ → P
⊥-elim ()               



-- Negation of a statement

{-- ¬ entered as \neg --}

infix 3 ¬_

¬_ : Set → Set 
¬ P = P → ⊥

{-

¬ P, negation of P, is understood as the implication P → ⊥ , ie P implies false

if P is true, then it has some proofs,
to have a proof of ¬ P is then to have a function from P (which is nonempty) to ⊥ (which is empty);
such a function cannot exist

if P is false, then it has no proofs,
to have a proof of ¬ P is then to have a function from P (which is empty) to ⊥ (which is empty);
this function exists and is trivial
-} 

contrapos : {P Q : Set} → (P → Q) → (¬ Q → ¬ P)
   -- f : P → Q, g : Q → ⊥, p : P, need to produce a proof of false
contrapos f g p =  g (f p) 


-- Decidability of a statement

-- P is decided if either P itself has a proof or its negation has

data Dec (P : Set) : Set where 
  yes : P → Dec P 
  no  : ¬ P → Dec P



-- Unit type

{-
⊤ is entered as \top
-}

{-
data ⊤ : Set where        -- canonical singleton set / 
                          -- canonically true statement
  tt : ⊤                  -- here x ≡ tt for any x
-}

record ⊤ : Set where      -- canonical singleton set /
                          -- canonically true statement

tt : ⊤
tt = record { }           -- here x = tt (definitional equality) for any x

infix 3 ‖_‖ 

‖_‖ : {P : Set} → Dec P → Set    -- squashing of decidable propositions
‖ yes _ ‖ = ⊤
‖ no _ ‖ = ⊥

lose : {P : Set} → (p : Dec P) → P → ‖ p ‖
lose (yes _) _ = tt
lose (no p) q = p q

recover : {P : Set} → (p : Dec P) → { _ : ‖ p ‖ } → P 
recover (yes p) = p
recover (no _) {()}



