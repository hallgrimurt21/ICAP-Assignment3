-- Intro to computer-assisted proof

-- Propositional equality


{-# OPTIONS --allow-unsolved-metas #-}

module PropositionalEquality where

{-
≡ is entered as \equiv or \==
-}

infix 4 _≡_

data _≡_ {A : Set} : A → A → Set where
  refl : {x : A} → x ≡ x

{-
x ≡ y is the type of proofs of equality of x and y.

x ≡ y is empty if x is not equal to y.
x ≡ y consists of exactly one element refl (to be precise refl {x}) when x and y are definitionally equal.  

x ≡ y is *propositional* equality of x and y. Such an equality is a proposition, it can be true of false,
requires proof.
It is different the *definitional* equality x = y.
-}

sym : {A : Set} → {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} → {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl refl = refl


cong : {A B : Set} → (f : A → B) → {x y : A} → x ≡ y → f x ≡ f y
-- cong {A} {B} f {x} {.x} refl = refl
cong f refl = refl 

cong₂ : {A B C : Set} → (_*_ : A → B → C) → {x y : A} → {u v : B} →
      x ≡ y → u ≡ v → x * u ≡ y * v
cong₂ _ refl refl = refl

subst : {A : Set} → (P : A → Set) → {x y : A} → x ≡ y → P x → P y
subst _ refl p = p 

subst₂ : {A B : Set} → (_∼_ : A → B → Set) → {x y : A} → {u v : B} →
      x ≡ y → u ≡ v → x ∼ u → y ∼ v
subst₂ _ refl refl p = p 


infix 3 _□
infixr 2 _≡⟨_⟩_
infixr 2 _=⟨⟩_

data _≡…≡_ {A : Set} : A → A → Set where
  _□ : (x : A) → x ≡…≡ x
  _≡⟨_⟩_ : (x : A) → {y z : A} → x ≡ y → y ≡…≡ z → x ≡…≡ z
  _=⟨⟩_ : (x : A) → {z : A} → x ≡…≡ z → x ≡…≡ z


infix 1 proof_

proof_ : {A : Set} → {x y : A} → x ≡…≡ y → x ≡ y
proof (x □) = refl
proof (x ≡⟨ p ⟩ c) = trans p (proof c)
proof (x =⟨⟩ c) = proof c 


