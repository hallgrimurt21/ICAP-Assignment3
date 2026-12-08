-- Intro to computer-assisted proof

-- Binary search trees

{-# OPTIONS --allow-unsolved-metas #-}

module BST where

open import Bool
open import Nat
open import List
open import PropositionalEquality
open import Logic


infix 4 _≥_

_≥_ : ℕ → ℕ → Set
m ≥ n = n ≤ m


-- Trees and the property of being a binary search tree 

infix 5 _◁_▷_

data Tree : Set where
  lf : Tree
  _◁_▷_ : Tree → ℕ → Tree → Tree


t1 : Tree
t1 = (lf ◁ 1 ▷ lf) ◁ 3 ▷ (lf ◁ 5 ▷ lf)


t2 : Tree
t2 = ((lf ◁ 3 ▷ lf) ◁ 9 ▷ lf) ◁ 2 ▷ (lf ◁ 5 ▷ lf) 


data All (P : ℕ → Set) : Tree → Set where
  lfA : All P lf
  brA : {n : ℕ} → {l r : Tree} → All P l → P n → All P r → All P (l ◁ n ▷ r)

data BS : Tree → Set where
  lfB : BS lf
  brB : {n : ℕ} → {l r : Tree} → All (_≥_ n) l → All (_≤_ n) r →   BS l → BS r → BS (l ◁ n ▷ r)


BSt1 : BS t1
BSt1 = brB (brA lfA (s≤s z≤n) lfA) (brA lfA (s≤s (s≤s (s≤s z≤n))) lfA)
         (brB lfA lfA lfB lfB) (brB lfA lfA lfB lfB) 

BSt2 : BS t2
BSt2 = {!!} 

¬BSt2 : ¬ BS t2
¬BSt2 =  λ { (brB (brA _ (s≤s (s≤s ())) _) _ _ _) }



-- Insert

{-
data Tri : Set where
  lt : Tri
  eq : Tri
  gt : Tri

comp : ℕ → ℕ → Tri
comp zero zero = eq
comp zero (suc n) = lt
comp (suc m) zero = gt
comp (suc m) (suc n) = comp m n
-}

data Tri (n : ℕ) : ℕ → Set where
  lt : {m : ℕ} → ¬ n ≡ m → n ≤ m → Tri n m 
  eq : Tri n n 
  gt : {m : ℕ} → ¬ n ≡ m → n ≥ m → Tri n m


comp : (n : ℕ) → (m : ℕ)  → Tri n m 
comp zero zero = eq
comp zero (suc n) = lt (λ ()) z≤n
comp (suc m) zero = gt (λ ()) z≤n 
comp (suc m) (suc n) with comp m n
comp (suc m) (suc n) | lt p q = lt ( λ { refl → p refl }) (s≤s q) 
comp (suc m) (suc .m) | eq = eq
comp (suc m) (suc n) | gt p q = gt ( λ { refl → p refl }) (s≤s q)


insert : ℕ → Tree → Tree
insert n lf = lf ◁ n ▷ lf
insert n (l ◁ m ▷ r) with comp n m
insert n (l ◁ m ▷ r) | lt _ _ = insert n l ◁ m ▷ r
insert n t@(l ◁ .n ▷ r) | eq = t
insert n (l ◁ m ▷ r) | gt _ _ = l ◁ m ▷ insert n r 


-- Proof that insert preserves BSTness of a tree

insert-All : {P : ℕ → Set} → {n : ℕ} → {t : Tree} → P n → All P t → All P (insert n t)
insert-All np lfA = brA lfA np lfA
insert-All {_} {n} {_ ◁ m ▷ _} np (brA lp mp rp) with comp n m
insert-All {_} {n} {_ ◁ m ▷ _} np (brA lp mp rp) | lt n≠m n<m = brA (insert-All np lp) mp rp
insert-All {_} {.m} {_ ◁ m ▷ _} np q | eq = q
insert-All {_} {n} {_ ◁ m ▷ _} np (brA lp mp rp) | gt n≠m n>m = brA lp mp (insert-All np rp) 

insert-pres-BS : {n : ℕ} → {t : Tree} → BS t → BS (insert n t)
insert-pres-BS {n} {.lf} lfB = brB lfA lfA lfB lfB
insert-pres-BS {n} {l ◁ m ▷ r} (brB l<m r>m lB rB) with comp n m
insert-pres-BS {n} {l ◁ m ▷ r} (brB l<m r>m lB rB) | lt n≠m n≤m = brB (insert-All n≤m l<m) r>m (insert-pres-BS lB) rB 
insert-pres-BS {.m} {l ◁ m ▷ r} p | eq = p
insert-pres-BS {n} {l ◁ m ▷ r} (brB l<m r>m lB rB) | gt n≠m n≥m = brB l<m (insert-All n≥m r>m) lB (insert-pres-BS rB) 



-- Boolean find

findᵇ : ℕ → Tree → Bool
findᵇ n lf = false
findᵇ n (l ◁ m ▷ r) with comp n m
... | lt _ _ = findᵇ n l
findᵇ n (_ ◁ .n ▷ _) | eq = true
... | gt _ _ = findᵇ n r 


infix 4 _∈_ 

data _∈_ (n : ℕ) : Tree → Set where
  here : {l r : Tree} → n ∈ l ◁ n ▷ r
  left : {m : ℕ} → {l r : Tree} → n ∈ l → n ∈ l ◁ m ▷ r
  right : {m : ℕ} → {l r : Tree} → n ∈ r → n ∈ l ◁ m ▷ r

9∈t2 : 9 ∈ t2
9∈t2 = left here

¬4∈t2 : ¬ 4 ∈ t2
¬4∈t2 (left (left (left ())))
¬4∈t2 (left (left (right ())))
¬4∈t2 (right (left ()))
¬4∈t2 (right (right ()))


-- Correct-by-construction find

All-∈ : {n : ℕ} → {t : Tree} → (P : ℕ → Set) → All P t → n ∈ t → P n
All-∈ P (brA lp mp rp) here = mp
All-∈ P (brA lp mp rp) (left q) = All-∈ P lp q
All-∈ P (brA lp mp rp) (right q) = All-∈ P rp q 


find : (n : ℕ) → (t : Tree) → BS t → Dec (n ∈ t)
find n lf _  = no λ () 
find n (l ◁ m ▷ r) _ with comp n m
find n (l ◁ m ▷ r) (brB _ r≥m lbs _) | lt n≠m n≤m with find n l lbs
... | yes n∈l = yes (left n∈l)
... | no n∉l = no      λ { (left n∈l) → n∉l n∈l ;
                           here → n≠m refl ;     -- n≠m : n ≡ m → ⊥   ,  refl : n ≡ n
                           (right n∈r) → n≠m (≤-antisym n≤m (All-∈ (_≤_ m) r≥m n∈r) )  } 
find n (l ◁ .n ▷ r) _ | eq = yes here 
find n (l ◁ m ▷ r) (brB l≤m _ _ rbs) | gt n≠m n≥m with find n r rbs 
... | yes n∈r = yes (right n∈r) 
... | no n∉r = no  λ { (left n∈l) → n≠m (≤-antisym (All-∈ (_≥_ m) l≤m n∈l) n≥m) ;
                       here → n≠m refl ;
                       (right n∈r) → n∉r n∈r }  


-- Delete (deletes one copy of multiple)

max : Tree → ℕ → Tree → ℕ           -- max l m r finds the maximum in l ◁ m ▷ r
max _ m lf = m
max _ _ (l ◁ m ▷ r) = max l m r


deletemax : Tree → ℕ → Tree → Tree   -- deletemax deletes the maximum in l ◁ m ▷ r
deletemax l _ lf = l
deletemax l m (l' ◁ m' ▷ r') = l ◁ m ▷ deletemax l' m' r' 

delete : ℕ → Tree → Tree              -- delete n t deletes n from t
                                         -- if it is there
delete n lf = lf
delete n (l ◁ m ▷ r) with comp n m
delete n (l ◁ m ▷ r) | lt _ _ = delete n l ◁ m ▷ r
delete n (lf ◁ .n ▷ r) | eq = r
delete n ((l' ◁ m' ▷ r') ◁ .n ▷ r) | eq = deletemax l' m' r' ◁ max l' m' r' ▷ r
delete n (l ◁ m ▷ r) | gt _ _ = l ◁ m ▷ delete n r 



-- Proof that delete preserves BSTness of a tree

lemma-All : (P : ℕ → Set) → (t t' : Tree) →
                    ((x : ℕ) → x ∈ t' → x ∈ t)  → All P t → All P t'
lemma-All P t t' f p = {!!} 


maxpos : (l : Tree) → (m : ℕ) → (r : Tree) → max l m r ∈ l ◁ m ▷ r
maxpos _ _ lf = here
maxpos _ _ (l ◁ m ▷ r) = right (maxpos l m r) 


deletemax-refl-∈ : {l : Tree} → {m : ℕ} → {r : Tree} →
                    (x : ℕ) → x ∈ deletemax l m r → x ∈ l ◁ m ▷ r
deletemax-refl-∈ {l} {m} {lf} x p = left p
deletemax-refl-∈ {l} {.x} {l' ◁ m' ▷ r'} x here = here
deletemax-refl-∈ {l} {m} {l' ◁ m' ▷ r'} x (left p) = left p
deletemax-refl-∈ {l} {m} {l' ◁ m' ▷ r'} x (right p) = right (deletemax-refl-∈  x p ) 


deletemax-pres-bs : {l : Tree} → {m : ℕ} → {r : Tree} →
                    BS (l ◁ m ▷ r) → BS (deletemax l m r)
deletemax-pres-bs {l} {_} {lf} (brB _ _ lbs _) = lbs
deletemax-pres-bs {l} {m} {r@(l' ◁ m' ▷ r')} (brB l≤m r≥m lbs rbs) =
  brB l≤m (lemma-All (_≤_ m) r (deletemax l' m' r') deletemax-refl-∈ r≥m)
      lbs (deletemax-pres-bs rbs)



delete-refl-∈ : {n : ℕ} → {t : Tree} →
                    (x : ℕ) → x ∈ delete n t → x ∈ t
-- delete-refl-∈ {n} {lf} x ()                     
delete-refl-∈ {n} {l ◁ m ▷ r} x p with comp n m
delete-refl-∈ {n} {l ◁ m ▷ r} .m here | lt _ _ = here
delete-refl-∈ {n} {l ◁ m ▷ r} x (left p) | lt _ _  = left (delete-refl-∈ x p)
delete-refl-∈ {n} {l ◁ m ▷ r} x (right p) | lt _ _  = right p
delete-refl-∈ {.m} {lf ◁ m ▷ r} x p | eq = right p
delete-refl-∈ {.m} {(l' ◁ m' ▷ r') ◁ m ▷ r} .(max l' m' r') here | eq = left (maxpos l' m' r') 
delete-refl-∈ {.m} {(l' ◁ m' ▷ r') ◁ m ▷ r} x (left p) | eq = left (deletemax-refl-∈ x p)
delete-refl-∈ {.m} {(l' ◁ m' ▷ r') ◁ m ▷ r} x (right p) | eq = right p
delete-refl-∈ {n} {l ◁ m ▷ r} .m here | gt _ _  = here
delete-refl-∈ {n} {l ◁ m ▷ r} x (left p) | gt _ _  = left p
delete-refl-∈ {n} {l ◁ m ▷ r} x (right p) | gt _ _ = right (delete-refl-∈  x p)                      

delete-pres-bs : {n : ℕ} → {t : Tree} → BS t → BS (delete n t)
delete-pres-bs {n} {.lf} lfB = lfB
delete-pres-bs {n} {l ◁ m ▷ r} (brB l≤m r≥m lbs rbs) with comp n m
delete-pres-bs {n} {l ◁ m ▷ r} (brB l≤m r≥m lbs rbs) | lt n≠m n≤m =
  brB (lemma-All (_≤ m) l (delete n l) (delete-refl-∈ {n} {l}) l≤m) r≥m (delete-pres-bs lbs) rbs
delete-pres-bs {.m} {lf ◁ m ▷ r} (brB l≤m r≥m lbs rbs) | eq = rbs
delete-pres-bs {.m} {l@(l' ◁ m' ▷ r') ◁ m ▷ r} (brB l≤m r≥m lbs rbs) | eq =
  brB {!!} {!!} (deletemax-pres-bs lbs) rbs
delete-pres-bs {n} {l ◁ m ▷ r} (brB l≤m r≥m lbs rbs) | gt n≠m n≥m =
  brB l≤m ((lemma-All (_≥ m) r (delete n r) (delete-refl-∈ {n} {r}) r≥m)) lbs (delete-pres-bs rbs)  


-- "Intrinsic" binary search trees

data BST (ℓ u : ℕ) : Set where
  lf : ℓ ≤ u → BST ℓ u 
  br : (n : ℕ) →  BST ℓ n → BST n u → BST ℓ u

-- A version of lf helps one avoid producing proofs, uses the decider of ≤

-- The proofs of ≤, where possible, are produced by Agda during type-checking 

lf⁻ : {ℓ u : ℕ} → { _ : ‖ ℓ ≤? u ‖ } → BST ℓ u
lf⁻ {ℓ} {u} {p} = lf (recover (ℓ ≤? u) {p}) 

-- bst1 is a valid BST

bst1 : BST 0 1000
bst1 = br 3
         (br 1 (lf z≤n) (lf (s≤s z≤n)))
         (br 4 (lf (s≤s (s≤s (s≤s z≤n)))) (lf (s≤s (s≤s (s≤s (s≤s z≤n) ) ) )))

bst1' : BST 0 1000
bst1' = br 3 (br 1 lf⁻ lf⁻) (br 4 lf⁻ lf⁻)

-- bst2 is in fact not a BST
-- The hole requires a proof of 5 ≤ 3, which does not exist

bst2 : BST 0 1000
bst2 = br 3
         (br 5 (lf z≤n) (lf {!!}))
         (br 4 (lf (s≤s (s≤s (s≤s z≤n)))) (lf (s≤s (s≤s (s≤s (s≤s z≤n) ) ) )))
        
-- The 2nd lf⁻ here is yellow because there is no proof of ‖ 5 ≤? 3 ‖ , i.e., ⊥

bst2' : BST 0 1000
bst2' = br 3 (br 5 lf⁻ lf⁻) (br 4 lf⁻ lf⁻)


-- Insert into an intrinsic BST,
-- requires that the element to insert is within bounds 

insertBST : {ℓ u : ℕ} → (n : ℕ) → ℓ ≤ n → n ≤ u → BST ℓ u → BST ℓ u
insertBST n ℓ≤n n≤u (lf ℓ≤u) = br n (lf ℓ≤n) (lf n≤u) 
insertBST n ℓ≤n n≤u (br m l r) with comp n m
insertBST n ℓ≤n n≤u (br m l r) | lt n≠m n≤m = br m (insertBST n ℓ≤n n≤m l) r 
insertBST n ℓ≤n n≤u t@(br .n l r) | eq = t
insertBST n ℓ≤n n≤u (br m l r) | gt n≠m n≥m = br m l (insertBST n n≥m n≤u r) 

insertBST⁻  : {ℓ u : ℕ} → (n : ℕ) → {_ :  ‖ ℓ ≤? n ‖} → {_ :  ‖ n ≤? u ‖} → BST ℓ u → BST ℓ u
insertBST⁻ {ℓ} {u} n {p} {q} t = insertBST n (recover (ℓ ≤? n) {p}) (recover (n ≤? u) {q}) t 

-- We really do not want to use insertBST directly

test1 = insertBST 2 z≤n (s≤s (s≤s z≤n)) bst1'

-- A better way is with insertBST⁻

test1' = insertBST⁻ 2 bst1'

-- This insert is not ok, since there is no proof of ‖ 1005 ≤? 1000 ‖ , i.e., ⊥

test2' = insertBST⁻ 1005 bst1'
-- test2 = insertBST⁻ 1005 {tt} {{!!}} bst1'


-- You could also insert out of bounds, but the correct signature is then different

-- insertBST : {ℓ u : ℕ} → (n : ℕ) → BST ℓ u → BST (n min ℓ) (n max u)
