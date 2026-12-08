-- Intro to computer-assisted proof

-- Natural numbers

{-# OPTIONS --allow-unsolved-metas #-}

module Nat where

open import Bool
open import PropositionalEquality
open import Logic


{-
ℕ is entered as \bN
-}

-- Natural numbers

data ℕ : Set where
  zero : ℕ
  suc : ℕ → ℕ

one : ℕ
one = suc zero

two : ℕ
two = suc one

three : ℕ
three = suc two 

{-# BUILTIN NATURAL ℕ #-}



-- Addition, multiplication, powers / exponentiation

infixl 6 _+_

_+_ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m) 


infixl 6 _+'_

_+'_ : ℕ → ℕ → ℕ
zero +' m = m
suc n +' m = n +' suc m


suc-lemma : (n m : ℕ) →  suc (n + m) ≡ n + suc m
suc-lemma zero m = refl
suc-lemma (suc n) m =  cong suc (suc-lemma n m)  

+-+' : (n m : ℕ) → n + m ≡ n +' m
+-+' zero m = refl
+-+' (suc n) m =  trans (suc-lemma n m) (+-+' n (suc m)) 



+-identityˡ : (n : ℕ) → zero + n ≡ n 
+-identityˡ n = refl 

+-identityʳ : (n : ℕ) → n ≡ n + zero
+-identityʳ zero = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n) 

+-assoc : (n m p : ℕ) → (n + m) + p ≡ n + (m + p)
+-assoc zero m p = refl
+-assoc (suc n) m p = cong suc (+-assoc n m p) 


+-comm : (n m : ℕ) → n + m ≡ m + n
+-comm zero m = +-identityʳ m
+-comm (suc n) m = -- trans (cong suc (+-comm n m)) (suc-lemma n m)
 proof
   suc n + m
 =⟨⟩
   suc (n + m)
 ≡⟨  cong suc (+-comm n m)  ⟩
   suc (m + n)
 ≡⟨  suc-lemma m n ⟩  
   m + suc n
 □


infixl 7 _*_

_*_ : ℕ → ℕ → ℕ
zero * m = zero
--suc zero * m = m    -- we could "optimize" here  
suc n * m = m + n * m



*-zeroˡ : (n : ℕ) → zero * n ≡ zero
*-zeroˡ n = refl

*-zeroʳ : (n : ℕ) → zero ≡ n * zero
*-zeroʳ zero = refl
*-zeroʳ (suc n) = *-zeroʳ n

*-distribˡ : (m n p : ℕ) → m * (n + p) ≡ m * n + m * p
*-distribˡ zero n p = refl
*-distribˡ (suc m) n p = {!!} 

*-distribʳ : (m n p : ℕ) → (m + n) * p ≡ m * p + n * p
*-distribʳ zero n p = refl
*-distribʳ (suc m) n p =
         -- trans (cong (_+_ p) (*-distribʳ m _ _)) (sym (+-assoc p _ _ ))
 proof
    (suc m + n) * p
  =⟨⟩
    suc (m + n) * p
  =⟨⟩  
    p + (m + n) * p
  ≡⟨ cong (_+_ p) (*-distribʳ m n p)  ⟩  
    p + (m * p + n * p)
  ≡⟨ sym (+-assoc p _ _) ⟩
    (p + m * p) + n * p
  =⟨⟩
    suc m * p + n * p
  □



*-identityˡ : (n : ℕ) → one * n ≡ n 
*-identityˡ n = sym (+-identityʳ n) 

*-identityʳ : (n : ℕ) → n ≡ n * one
*-identityʳ zero = refl
*-identityʳ (suc n) = cong suc (*-identityʳ n)

*-assoc : (n m p : ℕ) → (n * m) * p ≡ n * (m * p)
*-assoc zero m p = refl
*-assoc (suc n) m p =
  proof
    (suc n * m) * p
  =⟨⟩  
    (m + n * m) * p
  ≡⟨ *-distribʳ m (n * m) p ⟩
    m * p + (n * m) * p
  ≡⟨ cong (_+_ (m * p)) (*-assoc n m p) ⟩
    m * p + n * (m * p)
  =⟨⟩
    suc n * (m * p)   
  □

*-comm : (n m : ℕ) → n * m ≡ m * n
*-comm zero m = *-zeroʳ m
*-comm (suc n) m =
  proof
    suc n * m
  =⟨⟩
    m + n * m
  ≡⟨ cong₂ _+_ (*-identityʳ m) (*-comm n m) ⟩  
    m * 1 + m * n
  ≡⟨ sym (*-distribˡ m 1 n) ⟩
    m * (1 + n)
  =⟨⟩ 
    m * suc n
  □


infixr 8 _^_

_^_ : ℕ → ℕ → ℕ
n ^ zero = one
n ^ suc m =  n * n ^ m


^-identityʳ : (n : ℕ) → n ≡ n ^ one
^-identityʳ n = {!!}  

^-'assoc' : (m n p : ℕ) → (m ^ n) ^ p ≡ m ^ (n * p)
^-'assoc' m n p = {!!} 


erik : (n : ℕ) → n * n ≡ n ^ 2
erik n =  cong (_*_ n) (*-identityʳ n) 

^-distribˡ : (m n p : ℕ) → m ^ (n + p) ≡ m ^ n * m ^ p
^-distribˡ m n p  = {!!} 

^-distribʳ : (m n p : ℕ) → (m * n) ^ p ≡ m ^ p * n ^ p
^-distribʳ m n p  = {!!} 





-- Binary numerals


infixl 7 _:>_

{- ▷ is entered as \rhd -} 

data Bin : Set where
  ▷ : Bin
  _:>_ : Bin → Bool → Bin


fiveB = ▷ :> true :> false :> true


bit2nat : Bool → ℕ
bit2nat true = 1
bit2nat false = 0 

bin2nat : Bin → ℕ
bin2nat ▷ = zero
bin2nat (n :> b) = bit2nat b + 2 * bin2nat n


sucB : Bin → Bin
sucB ▷ = ▷ :> true
sucB (n :> true) =  sucB n :> false
sucB (n :> false) = n :> true 


infixl 5 _+B_

_+B_ : Bin → Bin → Bin
▷ +B m = m
n :> b +B ▷ = n :> b
n :> b +B m :> c = (if b ∧ c then sucB (n +B m) else (n +B m)) :> (b xor c) 

sucB-correct : (n : Bin) → bin2nat (sucB n) ≡ suc (bin2nat n)
sucB-correct n = {!!} 

+B-correct : (n m : Bin) → bin2nat (n +B m) ≡ bin2nat n + bin2nat m
+B-correct n m = {!!} 



-- Deciding equality

-- Boolean decider, only says true or false

infix 4 _≡ᵇ_

_≡ᵇ_ : ℕ → ℕ → Bool
zero ≡ᵇ zero = true
zero ≡ᵇ suc m = false
suc n ≡ᵇ zero = false
suc n ≡ᵇ suc m = n ≡ᵇ m 


-- Correctness of the decider (wrt _≡_)

≡2≡ᵇ : {n m : ℕ} → n ≡ m → (n ≡ᵇ m) ≡ true
≡2≡ᵇ {zero} {.zero} refl = refl
≡2≡ᵇ {suc n} {.(suc n)} refl = ≡2≡ᵇ {n} {n} refl 

≡ᵇ2≡ : {n m : ℕ} → (n ≡ᵇ m) ≡ true → n ≡ m
-- ≡ᵇ2≡ {n} {m} p  = {!!}       -- we cannot pattern match on p, so need to pattern match on n and m
≡ᵇ2≡ {zero} {zero} p = refl 
-- ≡ᵇ2≡ {zero} {suc m} ()     -- these lines can be commented in or out, they are not mandatory
-- ≡ᵇ2≡ {suc n} {zero} () 
≡ᵇ2≡ {suc n} {suc m} p = cong suc (≡ᵇ2≡ {n} {m} p)  

{-
≡ᵇfalse : {n m : ℕ} → (n ≡ᵇ m) ≡ false → ¬ n ≡ m
≡ᵇfalse {n} {m} p  = contrapos (≡2≡ᵇ {n} {m})  (λ q → {!!} ) 
-}


≡ᵇfalse : {n m : ℕ} → (n ≡ᵇ m) ≡ false → ¬ n ≡ m
-- ≡ᵇfalse {zero} {zero} () q   -- these lines are not mandatory
-- ≡ᵇfalse {zero} {suc m} refl ()
≡ᵇfalse {suc n} {suc .n}p refl = ≡ᵇfalse {n} {n} p refl 


-- Decider for equality that also returns proofs

infix 4 _≡?_

_≡?_ : (n m : ℕ) → Dec (n ≡ m)
zero ≡? zero = yes refl 
zero ≡? suc m = no (λ ())
suc n ≡? zero = no (λ ()) 
suc n ≡? suc m with n ≡? m
... | yes p = yes (cong suc p)
... | no p  = no  (λ { refl → p refl })  




-- Order

{- ≤ is entered as \le -}


infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : {n : ℕ} → zero ≤ n
  s≤s : {n m : ℕ} → n ≤ m → suc n ≤ suc m


3≤5 : 3 ≤ 5
3≤5 = s≤s (s≤s (s≤s (z≤n {2}))) 


≤-refl : {n : ℕ} → n ≤ n
≤-refl {zero} = z≤n
≤-refl {suc n} = s≤s ≤-refl  

≤-trans : {n m p : ℕ} → n ≤ m → m ≤ p → n ≤ p
≤-trans {.zero} {m} {p} (z≤n {m}) _ = z≤n {p}
≤-trans {.(suc _)} {.(suc _)} {.(suc _)} (s≤s q) (s≤s r) = s≤s (≤-trans q r)


≤-antisym  : {n m : ℕ} → n ≤ m → m ≤ n → n ≡ m
≤-antisym {.zero} {.zero} z≤n z≤n = refl
≤-antisym {.(suc _)} {.(suc _)} (s≤s q) (s≤s r) = cong suc (≤-antisym q r)


≤-total : {n m : ℕ} → ¬ n ≤ m → m ≤ n
≤-total {n} {zero} p = z≤n
≤-total {zero} {suc m} p with p z≤n
... | ()
≤-total {suc n} {suc m} p = s≤s (≤-total {n} {m} (λ q → p (s≤s q)))  


-- Decider for order

infix 4 _≤ᵇ_

_≤ᵇ_ : ℕ → ℕ → Bool
zero ≤ᵇ _ = true
suc n ≤ᵇ zero = false
suc n ≤ᵇ suc m = n ≤ᵇ m 


-- Correctness of the decider (wrt _≤_)

≤ᵇ2≤ : {n m : ℕ} → n ≤ m → (n ≤ᵇ m) ≡ true
≤ᵇ2≤ {.zero} {m} z≤n = refl
≤ᵇ2≤ {suc n} {suc m} (s≤s p) = ≤ᵇ2≤ {n} {m} p 

≤2≤ᵇ : {n m : ℕ} → (n ≤ᵇ m) ≡ true → n ≤ m
≤2≤ᵇ {zero} {m} p = z≤n
-- ≤2≤ᵇ (suc n) (suc m) ()
≤2≤ᵇ {suc n} {suc m} p = s≤s (≤2≤ᵇ {n} {m} p) 


-- Decider for order that also returns proofs

_≤?_ : (n m : ℕ) → Dec (n ≤ m) 
zero ≤? _ = yes z≤n 
suc n ≤? zero = no (λ ()) 
suc n ≤? suc m with n ≤? m
... | yes p = yes (s≤s p)
... | no p = no (λ { (s≤s q) →  p q })



infix 4 _≤'_

data _≤'_ : ℕ → ℕ → Set where
  +≡ : {m n : ℕ} → (k : ℕ)→ m + k ≡ n → m ≤' n

3≤'5 : 3 ≤' 5
3≤'5 = +≡ 2 refl


≤2≤' : {m n : ℕ} → m ≤ n → m ≤' n
≤2≤' {.zero} {n} z≤n = +≡ n refl
≤2≤' {suc m} {suc n} (s≤s p) with ≤2≤' {m} {n} p
... | +≡ k q = +≡ k (cong suc q) 
