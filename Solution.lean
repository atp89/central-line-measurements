module

public import Init

/-! # Quadratic measurement panels on a central line -/

@[expose] public section
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace CentralLine

variable {R : Type} [Field R] [IsCharP R 0] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def val (a b s z : R) : R := s^2 + a*s*z + b*z^2

def test (a b c d : R) : R := val a b (d-b) (a-c)

def rival (a b c d : R) : Prop :=
  ∃ s z : R, z ≠ 0 ∧ val a b s z = 1 ∧ val c d s z = 1

theorem normalForm (a b c d s z : R) (hz : z ≠ 0)
    (hi : val a b s z = 1) (hj : val c d s z = 1) :
    (a-c)*s = (d-b)*z ∧ (a-c)^2 = test a b c d * z^2 := by
  unfold val at hi hj
  have E : (a-c)*s = (d-b)*z := by
    have H : ((a-c)*s-(d-b)*z)*z = 0 := by grind
    grind
  refine ⟨E, ?_⟩
  unfold test val
  calc
    _ = ((a-c)*s)^2 + a*((a-c)*s)*((a-c)*z) + b*((a-c)*z)^2 := by
      have hh := congrArg (fun r : R => (a-c)^2*r) hi
      grind
    _ = _ := by rw [E]; grind

theorem squarePos (x : R) (h : x ≠ 0) : 0 < x^2 := by
  by_cases hx : 0 < x
  · have hh := OrderedRing.mul_pos hx hx
    grind
  · have hh : 0 < -x := by grind
    have hp := OrderedRing.mul_pos hh hh
    grind

theorem levelTest (a b c d : R) (h : a ≠ c)
    (roots : ∀ x : R, 0 < x → ∃ w : R, x*w^2 = 1) :
    rival a b c d ↔ 0 < test a b c d := by
  constructor
  · rintro ⟨s,z,hz,hi,hj⟩
    have e := (normalForm a b c d s z hz hi hj).2
    have ha := squarePos (a-c) (by grind)
    rw [e] at ha
    have hz2 : 0 ≤ z^2 := OrderedRing.sq_nonneg
    by_cases hn : 0 < test a b c d
    · exact hn
    · have hp : 0 ≤ -test a b c d := by grind
      have hn' := OrderedRing.mul_nonneg hp hz2
      have hn2 : -test a b c d*z^2 = -(test a b c d*z^2) := by grind
      rw [hn2] at hn'
      grind
  · intro hp
    obtain ⟨w, hw⟩ := roots _ hp
    refine ⟨(d-b)*w,(a-c)*w,?_,?_,?_⟩
    · grind
    · unfold test val at hw
      unfold val
      grind
    · unfold test val at hw
      unfold val
      grind

theorem swapTest (a b c d : R) : test a b c d = test c d a b := by
  unfold test val
  grind

/-- The gap seconds, chord second, gap fourths and chord fourth. -/
def row (l a b : R) : Prop :=
  ((a=2 ∨ a= -2) ∧ b=1) ∨ (a=0 ∧ b=0) ∨
  ((a=14*l-12 ∨ a=12-14*l) ∧ b=32-31*l) ∨ (a=0 ∧ b= -3*l)

theorem gapPositive (l a c d : R) (hl : l < 1) (hp : 3*l ≠ 1)
    (ga : a=2 ∨ a= -2) (hc : row l c d) (reg : a ≠ c) :
    0 < test a 1 c d := by
  have E : test a 1 c d = (d+1-a*c/2)^2 := by
    unfold test val
    rcases ga with rfl | rfl <;> grind
  rw [E]
  apply squarePos
  rcases hc with ⟨hc,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hc,rfl⟩ | ⟨rfl,rfl⟩
  · rcases ga with rfl | rfl <;> rcases hc with rfl | rfl <;> grind
  · grind
  · rcases ga with rfl | rfl <;> rcases hc with rfl | rfl <;> grind
  · grind

theorem chordFourthPositive (l a : R) (hl : l < 1)
    (ha : a=14*l-12 ∨ a=12-14*l) :
    0 < test 0 (-3*l) a (32-31*l) := by
  have E : test 0 (-3*l) a (32-31*l) = 448*(1-l) + (4-3*l)*a^2 := by
    unfold test val
    rcases ha with rfl | rfl <;> grind
  rw [E]
  have h : 0 ≤ 4-3*l := by grind
  have hs : 0 ≤ a^2 := OrderedRing.sq_nonneg
  have hh := OrderedRing.mul_nonneg h hs
  grind

theorem allPositive (l a b c d : R) (hl : l < 1) (hp : 3*l ≠ 1)
    (hi : row l a b) (hj : row l c d) (reg : a ≠ c) :
    0 < test a b c d := by
  by_cases gi : (a=2 ∨ a= -2) ∧ b=1
  · rcases gi with ⟨g,rfl⟩
    exact gapPositive l a c d hl hp g hj reg
  by_cases gj : (c=2 ∨ c= -2) ∧ d=1
  · rcases gj with ⟨g,rfl⟩
    rw [swapTest]
    exact gapPositive l c a b hl hp g hi (Ne.symm reg)
  rcases hi with bad | ⟨rfl,rfl⟩ | ⟨ai,rfl⟩ | ⟨rfl,rfl⟩
  · exact False.elim (gi bad)
  · rcases hj with bad | ⟨rfl,rfl⟩ | ⟨aj,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim (gj bad)
    · contradiction
    · have h := squarePos (32-31*l) (by grind)
      unfold test val
      grind
    · contradiction
  · rcases hj with bad | ⟨rfl,rfl⟩ | ⟨aj,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim (gj bad)
    · rw [swapTest]
      have h := squarePos (32-31*l) (by grind)
      unfold test val
      grind
    · have he : test a (32-31*l) c (32-31*l) = (32-31*l)*(a-c)^2 := by
        unfold test val
        grind
      rw [he]
      exact OrderedRing.mul_pos (by grind) (squarePos _ (by grind))
    · rw [swapTest]
      exact chordFourthPositive l a hl ai
  · rcases hj with bad | ⟨rfl,rfl⟩ | ⟨aj,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim (gj bad)
    · contradiction
    · exact chordFourthPositive l c hl aj
    · contradiction

/-- Among all regular pairs from the six explicit quadratics, some pair
admits only the rotating solutions exactly at the exceptional mass. -/
theorem symmetricClassification (l : R) (_hl : 0 < l) (hu : l < 1)
    (roots : ∀ x : R, 0 < x → ∃ w : R, x*w^2 = 1) :
    (∃ a b c d : R, row l a b ∧ row l c d ∧ a ≠ c ∧ ¬rival a b c d)
      ↔ 3*l = 1 := by
  constructor
  · rintro ⟨a,b,c,d,hi,hj,reg,none⟩
    by_cases h : 3*l = 1
    · exact h
    · exact False.elim (none ((levelTest a b c d reg roots).mpr
        (allPositive l a b c d hu h hi hj reg)))
  · intro h
    have reg : (2:R) ≠ 0 := by grind
    refine ⟨2,1,0,-3*l,Or.inl ⟨Or.inl rfl,rfl⟩,
      Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)),reg,?_⟩
    rw [levelTest _ _ _ _ reg roots]
    have he : test 2 1 0 (-3*l) = (1-3*l)^2 := by unfold test val; grind
    rw [he,h]
    grind

/-- Exact cap test, including equality, for any family of linear speed coordinates. -/
theorem cappedPair {I : Type} (a b c d V : R) (u v : I → R) (reg : a ≠ c)
    (roots : ∀ x : R, 0 < x → ∃ w : R, x*w^2 = 1) :
    (∃ s z : R, z ≠ 0 ∧ val a b s z = 1 ∧ val c d s z = 1 ∧
        ∀ i, (u i*s+v i*z)^2 ≤ V^2) ↔
    0 < test a b c d ∧ ∀ i, (u i*(d-b)+v i*(a-c))^2 ≤ V^2*test a b c d := by
  constructor
  · rintro ⟨s,z,hz,hi,hj,hbound⟩
    have pos := (levelTest a b c d reg roots).mp ⟨s,z,hz,hi,hj⟩
    obtain ⟨he,hq⟩ := normalForm a b c d s z hz hi hj
    refine ⟨pos, fun i => ?_⟩
    have hh : ((u i*(d-b)+v i*(a-c))*z)^2 = ((u i*s+v i*z)*(a-c))^2 := by
      have ht : (u i*(d-b)+v i*(a-c))*z = u i*((d-b)*z)+v i*(a-c)*z := by grind
      rw [ht,←he]
      grind
    have hb : 0 ≤ V^2-(u i*s+v i*z)^2 := by have H := hbound i; grind
    have pq := OrderedRing.mul_nonneg hb (show 0 ≤ (a-c)^2 from OrderedRing.sq_nonneg)
    have haux : 0 ≤ (V^2*test a b c d-(u i*(d-b)+v i*(a-c))^2)*z^2 := by
      have ee : V^2*(a-c)^2 = V^2*(test a b c d*z^2) := by rw [hq]
      grind
    by_cases h : (u i*(d-b)+v i*(a-c))^2 ≤ V^2*test a b c d
    · exact h
    · have h' : 0 < (u i*(d-b)+v i*(a-c))^2 - V^2*test a b c d := by grind
      have n := OrderedRing.mul_pos h' (squarePos _ hz)
      grind
  · rintro ⟨pos, hb⟩
    obtain ⟨w, hw⟩ := roots _ pos
    refine ⟨(d-b)*w,(a-c)*w,?_,?_,?_,?_⟩
    · grind
    · unfold test val at hw
      unfold val
      grind
    · unfold test val at hw
      unfold val
      grind
    · intro i
      have h : 0 ≤ V^2*test a b c d-(u i*(d-b)+v i*(a-c))^2 := by
        have hh := hb i
        grind
      have k := OrderedRing.mul_nonneg h (show 0 ≤ w^2 from OrderedRing.sq_nonneg)
      have ee : V^2*(test a b c d*w^2) = V^2 := by rw [hw]; grind
      grind

/-- Two independent arm signs and the affine remaining equation. -/
theorem twoArms (a b t L k m : R) (ha : a^2=1) (hb : b^2=1)
    (hk : 0 < k) (hm : m < 0)
    (reading : (a=b ∧ 1+k*(a*t-L)=1) ∨ (a≠b ∧ m=1)) :
    (a=1 ∧ b=1 ∧ t=L) ∨ (a= -1 ∧ b= -1 ∧ t= -L) := by
  have hc : (a-1)*(a+1)=0 := by grind
  have hd : a=1 ∨ a= -1 := by grind
  have he : k*(a*t-L)=0 := by grind
  have hf : a*t-L=0 := by grind
  rcases hd with rfl | rfl <;> grind

/-- Two individual flips and a double flip in a forest with at least three edges.
A nonzero offset with coherent signs or a solution on a mixed branch exists. -/
theorem offsetObstruction (c s a b u v w : R) (reg : s ≠ 0) :
    (∃ t : R, t ≠ 0 ∧ c*t^2+s*t=0) ∨
    (∃ t : R, c*t^2+(s-2*a)*t+u=0) ∨
    (∃ t : R, c*t^2+(s-2*b)*t+v=0) ∨
    (∃ t : R, c*t^2+(s-2*a-2*b)*t+w=0) := by
  by_cases h : c=0
  · subst c
    by_cases h1 : s-2*a=0
    · by_cases h2 : s-2*b=0
      · have h3 : s-2*a-2*b ≠ 0 := by grind
        exact Or.inr (Or.inr (Or.inr ⟨-w/(s-2*a-2*b),by grind⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨-v/(s-2*b),by grind⟩))
    · exact Or.inr (Or.inl ⟨-u/(s-2*a),by grind⟩)
  · exact Or.inl ⟨-s/c,by grind,by grind⟩


/-- The extra root of a square row and a general row disappears precisely
when the general row vanishes on the square row's null line. -/
theorem cutTest (h k c : R) (reg : 2*c ≠ h)
    (roots : ∀ x : R, 0 < x → ∃ w : R, x*w^2 = 1) :
    ¬rival (2*c) (c^2) h k ↔ c^2-h*c+k=0 := by
  rw [levelTest _ _ _ _ reg roots]
  have e : test (2*c) (c^2) h k = (c^2-h*c+k)^2 := by
    unfold test val
    grind
  rw [e]
  constructor
  · intro hn
    by_cases hz : c^2-h*c+k=0
    · exact hz
    · exact False.elim (hn (squarePos _ hz))
  · intro hz
    rw [hz]
    grind

/-- After clearing the positive denominators, the left cut of the
outer fourth gives the exceptional middle mass. -/
theorem exceptionalMass (t B S : R) (ht : 0 < t)
    (outer : (1+t)*t^2*S + B*(t^2+1) = (1+t)*t^2) :
    t^4*S+B*(t-3)=0 ↔ (t^4+2*t+3)*B=t^4*(1+t) := by
  have E : (1+t)*(t^4*S+B*(t-3)) =
      t^4*(1+t)-(t^4+2*t+3)*B := by
    have H := congrArg (fun x : R => t^2*x) outer
    grind
  constructor
  · intro h
    rw [h] at E
    grind
  · intro h
    rw [h] at E
    have H : (1+t)*(t^4*S+B*(t-3))=0 := by grind
    have cancel : ∀ a b : R, a ≠ 0 → a*b=0 → b=0 := by intro a b ha hb; grind
    exact cancel (1+t) _ (by grind) H

/-- Quantitative version of the last step excluding a velocity escape.
The small quadratic correction leaves a uniform lower bound on the slope. -/
theorem escapeEstimate (w a b K m : R) (hm : 0 < m)
    (small : -m ≤ a*w ∧ a*w ≤ m) (large : 2*m ≤ b ∨ b ≤ -2*m)
    (bound : -K ≤ a*w^2+b*w ∧ a*w^2+b*w ≤ K) :
    -K ≤ m*w ∧ m*w ≤ K := by
  have h : m ≤ a*w+b ∨ a*w+b ≤ -m := by grind
  by_cases hw : 0 ≤ w
  · have H := OrderedRing.mul_nonneg (show 0 ≤ m by grind) hw
    rcases h with hp|hn
    · have h1 := OrderedRing.mul_nonneg (show 0 ≤ a*w+b-m by grind) hw
      grind
    · have h1 := OrderedRing.mul_nonneg (show 0 ≤ -(a*w+b)-m by grind) hw
      grind
  · have hw' : 0 ≤ -w := by grind
    have H := OrderedRing.mul_nonneg (show 0 ≤ m by grind) hw'
    rcases h with hp|hn
    · have h1 := OrderedRing.mul_nonneg (show 0 ≤ a*w+b-m by grind) hw'
      grind
    · have h1 := OrderedRing.mul_nonneg (show 0 ≤ -(a*w+b)-m by grind) hw'
      grind

/-- Two distinct positive levels on a common affine chart force a
noncoherent solution after rescaling. No quotient-algebra hypothesis is hidden. -/
theorem twoLevels {X I : Type} (f : I → X → R) (scale : R → X → X)
    (ell : X → R) (coherent : X → Prop)
    (quad : ∀ i w x, f i (scale w x) = w^2*f i x)
    (linear : ∀ w x, ell (scale w x) = w*ell x)
    (spin : ∀ x y, coherent x → coherent y → (ell x)^2 = (ell y)^2)
    (roots : ∀ r : R, 0 < r → ∃ w : R, r*w^2=1)
    (x y : X) (p q : R) (hp : 0 < p) (hq : 0 < q) (ne : p ≠ q)
    (hx : ell x=1) (hy : ell y=1) (fx : ∀ i, f i x=p) (fy : ∀ i, f i y=q) :
    ∃ z, ¬coherent z ∧ ∀ i, f i z=1 := by
  obtain ⟨u,hu⟩ := roots _ hp
  obtain ⟨v,hv⟩ := roots _ hq
  by_cases h : coherent (scale u x)
  · refine ⟨scale v y,?_,?_⟩
    · intro h'
      have e := spin _ _ h h'
      rw [linear,linear,hx,hy] at e
      have hh : u^2=v^2 := by grind
      rw [hh] at hu
      have he : (p-q)*v^2=0 := by grind
      grind
    · intro i
      rw [quad,fy]
      grind
  · refine ⟨scale u x,h,?_⟩
    intro i
    rw [quad,fx]
    grind

-- Written without divisions. A and B are inverse-power weights, a-b=d,
-- z=a/b, aA and z a B come from the quadratic correction.
theorem star_term (p a b z A B : R) (ratio : z*b = a) :
    (4-2*p)*(-2*a)*(B-A)-4*p*(a*z*B-a*A) =
      8*a*(A-B)-4*p*z*(a-b)*B := by
  have t : 4*p*z*b*B = 4*p*a*B := by
    calc
      _ = 4*p*(z*b)*B := by grind
      _ = _ := by rw [ratio]
  grind

theorem strict_term (u p z d B : R) (hu : u < 0) (hp : 0 < p) (hz : 0 < z)
    (hd : 0 < d) (hb : 0 < B) : 8*u-4*p*z*d*B < 0 := by
  have hz' := OrderedRing.mul_pos hp hz
  have hd' := OrderedRing.mul_pos hz' hd
  have h := OrderedRing.mul_pos hd' hb
  grind

theorem left_site (a A B : R) (ha : a < 0) (h : B < A) : a*(A-B)<0 := by
  have p : 0 < -a := by grind
  have q : 0 < A-B := by grind
  have r := OrderedRing.mul_pos p q
  grind

theorem right_site (a A B : R) (ha : 0 < a) (h : A < B) : a*(A-B)<0 := by
  have q : 0 < B-A := by grind
  have r := OrderedRing.mul_pos ha q
  grind

theorem nonpos_total (l : List R) (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have i := ih (by grind)
    have j : a ≤ 0 := h a (by simp)
    rw [List.sum_cons]
    grind

theorem no_flip (l : List R) (h : ∀ x ∈ l, x ≤ 0) (zero : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons] at zero
    have H : ∀ x ∈ t, x ≤ 0 := by grind
    have hh := nonpos_total t H
    have ha := h a (by simp)
    have hz : t.sum = 0 := by grind
    have u := ih H hz
    grind

-- Linearization of the rotating frame after the first readings.
theorem rotating_fourth (p g mg u mu : R) :
    g+(p-1)*mg+2*(u-mu-2*g) = (p-1)*mg-3*g+2*(u-mu) := by grind

theorem axial_branch (f mf u mu : R) (h : f+2*u=0) (hm : mf+2*mu=0) :
    2*(u-mu) = -(f-mf) := by grind

theorem gauge (c x u : R) (h : 2*u+c*x=0) (g : u=0) (hx : x ≠ 0) :
    c = 0 := by grind

-- l is the middle mass, g the centered velocity weight, H the winning threshold.
theorem low (l g : R) (hl : 0 < l) (hg : 0 < g) (ht : g ≤ l) :
    (2+g)*(1-3*l) < 2*(1-g) := by
  have P := OrderedRing.mul_pos hl hg
  grind

theorem high (l g : R) (hl : l < 1) (hg : 0 < g) :
    (2+g)*(3*l-1) < 1+3*l+2*g := by
  have H : 0 < 1-l := by grind
  have P := OrderedRing.mul_pos H hg
  grind

theorem range (u k q : R) (hk : 0 < k) (hq : 0 ≤ q) (hb : q ≤ 2*k)
    (he : k*u=q) : 0 ≤ u ∧ u ≤ 2 := by
  constructor
  · by_cases h : 0 ≤ u
    · exact h
    · have h' : 0 < -u := by grind
      have P := OrderedRing.mul_pos hk h'
      grind
  · by_cases h : u ≤ 2
    · exact h
    · have h' : 0 < u-2 := by grind
      have P := OrderedRing.mul_pos hk h'
      grind

theorem gap_adj (l s d a : R) (_hl : 0 < l) (ht : l < 1)
    (ha : a=14*l-12 ∨ a=12-14*l)
    (hs : s+d=1) (hc : (2-a)*s=(31-31*l)*d) :
    0 ≤ s ∧ s ≤ 2 ∧ -1 ≤ d ∧ d ≤ 1 := by
  have h : (33-31*l-a)*s=31-31*l := by
    have e : d=1-s := by grind
    rw [e] at hc
    grind
  have P := range s (33-31*l-a) (31-31*l) (by grind) (by grind) (by grind) h
  grind

-- Second chord with an adjacent fourth, after fixing S=1 by reversal.
theorem chord_adj (l d a : R) (_hl : 0 < l) (ht : l < 1)
    (ha : a=14*l-12 ∨ a=12-14*l)
    (hc : (32-31*l)*d= -a) : -2 ≤ d ∧ d ≤ 2 := by
  have P := range ((d+2)/2) (32-31*l) ((2*(32-31*l)-a)/2)
    (by grind) (by grind) (by grind) (by grind)
  grind

theorem ratio (l a : R) (_hl : 0 < l) (ht : l < 1)
    (ha : a=14*l-12 ∨ a=12-14*l) :
    4*a^2 < (32-28*l)^2 := by
  have P : 0 < 1-l := by grind
  rcases ha with h | h <;> rw [h] <;> grind

-- The two fourth forms lead to a single nonrotating direction.
theorem fourths (l s d a : R) (hl : 0 < l) (ht : l < 1)
    (ha : a=14*l-12 ∨ a=12-14*l)
    (he : (32-28*l)*d= -a*s) (hz : s^2=1+3*l*d^2) :
    d^2 ≤ 1 ∧ s^2 ≤ 4 := by
  have hd : 0 ≤ d^2 := OrderedRing.sq_nonneg
  have hs : 0 ≤ s^2 := OrderedRing.sq_nonneg
  have h1 : 0 < (32-28*l)^2 := by
    have k : 0 < 32-28*l := by grind
    have P := OrderedRing.mul_pos k k
    grind
  have k : 0 ≤ (32-28*l)^2-4*a^2 := by have p := ratio l a hl ht ha; grind
  have R1 := OrderedRing.mul_nonneg k hs
  have R2 : ((32-28*l)*d)^2 = (-a*s)^2 := by rw [he]
  have H : 4*d^2 ≤ s^2 := by
    by_cases q : 4*d^2 ≤ s^2
    · exact q
    · have J : 0 < 4*d^2-s^2 := by grind
      have P := OrderedRing.mul_pos h1 J
      have E : (32-28*l)^2 * (4*d^2-s^2) = -(((32-28*l)^2-4*a^2)*s^2) := by
        calc
          _ = 4*((32-28*l)*d)^2-(32-28*l)^2*s^2 := by grind
          _ = _ := by rw [R2]; grind
      rw [E] at P
      grind
  have K : 0 ≤ 1-l := by grind
  have M := OrderedRing.mul_nonneg K hd
  grind

/-- If all entries except an extreme one have common value a, the
two vanishing mass moments force this entry and the remaining entry to vanish.
Here M is total mass and m,x are the extreme mass and coordinate. -/
theorem endpointDeletion (M m x a b : R) (hM : 0 < M) (hm : 0 < m) (hx : x ≠ 0)
    (center : (M-m)*a+m*b=0) (moment : -m*x*a+m*x*b=0) :
    a=0 ∧ b=0 := by
  have H : (m*x)*(b-a)=0 := by grind
  have T : m*x ≠ 0 := by grind
  have C : ∀ u v : R, u ≠ 0 → u*v=0 → v=0 := by intro u v hu hv; grind
  have E := C _ _ T H
  have J : b=a := by grind
  rw [J] at center
  have hc : M*a=0 := by grind
  have ha := C _ _ (show M ≠ 0 by grind) hc
  grind

end CentralLine
