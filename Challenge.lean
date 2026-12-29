module

public import Init

/-! # Algebraic statements for pair-distance measurements

The field is linearly ordered of characteristic zero. The roots hypothesis is
positive inverse square root existence. The coordinate z vanishes on rotations.
The Newtonian reduction, analytic bounds and computational tables are separate. -/

@[expose] public section
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace CentralLine

variable {R : Type} [Field R] [IsCharP R 0] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def val (a b s z : R) : R := s^2 + a*s*z + b*z^2

def test (a b c d : R) : R := val a b (d-b) (a-c)

def rival (a b c d : R) : Prop :=
  ∃ s z : R, z ≠ 0 ∧ val a b s z = 1 ∧ val c d s z = 1

/-- The gap seconds, chord second, gap fourths and chord fourth. -/
def row (l a b : R) : Prop :=
  ((a=2 ∨ a= -2) ∧ b=1) ∨ (a=0 ∧ b=0) ∨
  ((a=14*l-12 ∨ a=12-14*l) ∧ b=32-31*l) ∨ (a=0 ∧ b= -3*l)

theorem endpointDeletion (M m x a b : R) (hM : 0 < M) (hm : 0 < m) (hx : x ≠ 0)
    (center : (M-m)*a+m*b=0) (moment : -m*x*a+m*x*b=0) :
    a=0 ∧ b=0 := by sorry

theorem normalForm (a b c d s z : R) (hz : z ≠ 0)
    (hi : val a b s z = 1) (hj : val c d s z = 1) :
    (a-c)*s = (d-b)*z ∧ (a-c)^2 = test a b c d * z^2 := by sorry

theorem levelTest (a b c d : R) (h : a ≠ c)
    (roots : ∀ x : R, 0 < x → ∃ w : R, x*w^2 = 1) :
    rival a b c d ↔ 0 < test a b c d := by sorry

theorem cappedPair {I : Type} (a b c d V : R) (u v : I → R) (reg : a ≠ c)
    (roots : ∀ x : R, 0 < x → ∃ w : R, x*w^2 = 1) :
    (∃ s z : R, z ≠ 0 ∧ val a b s z = 1 ∧ val c d s z = 1 ∧
        ∀ i, (u i*s+v i*z)^2 ≤ V^2) ↔
    0 < test a b c d ∧ ∀ i, (u i*(d-b)+v i*(a-c))^2 ≤ V^2*test a b c d := by sorry

theorem cutTest (h k c : R) (reg : 2*c ≠ h)
    (roots : ∀ x : R, 0 < x → ∃ w : R, x*w^2 = 1) :
    ¬rival (2*c) (c^2) h k ↔ c^2-h*c+k=0 := by sorry

theorem exceptionalMass (t B S : R) (ht : 0 < t)
    (outer : (1+t)*t^2*S + B*(t^2+1) = (1+t)*t^2) :
    t^4*S+B*(t-3)=0 ↔ (t^4+2*t+3)*B=t^4*(1+t) := by sorry

theorem symmetricClassification (l : R) (_hl : 0 < l) (hu : l < 1)
    (roots : ∀ x : R, 0 < x → ∃ w : R, x*w^2 = 1) :
    (∃ a b c d : R, row l a b ∧ row l c d ∧ a ≠ c ∧ ¬rival a b c d)
      ↔ 3*l = 1 := by sorry

theorem escapeEstimate (w a b K m : R) (hm : 0 < m)
    (small : -m ≤ a*w ∧ a*w ≤ m) (large : 2*m ≤ b ∨ b ≤ -2*m)
    (bound : -K ≤ a*w^2+b*w ∧ a*w^2+b*w ≤ K) :
    -K ≤ m*w ∧ m*w ≤ K := by sorry

theorem twoArms (a b t L k m : R) (ha : a^2=1) (hb : b^2=1)
    (hk : 0 < k) (hm : m < 0)
    (reading : (a=b ∧ 1+k*(a*t-L)=1) ∨ (a≠b ∧ m=1)) :
    (a=1 ∧ b=1 ∧ t=L) ∨ (a= -1 ∧ b= -1 ∧ t= -L) := by sorry

theorem offsetObstruction (c s a b u v w : R) (reg : s ≠ 0) :
    (∃ t : R, t ≠ 0 ∧ c*t^2+s*t=0) ∨
    (∃ t : R, c*t^2+(s-2*a)*t+u=0) ∨
    (∃ t : R, c*t^2+(s-2*b)*t+v=0) ∨
    (∃ t : R, c*t^2+(s-2*a-2*b)*t+w=0) := by sorry

theorem twoLevels {X I : Type} (f : I → X → R) (scale : R → X → X)
    (ell : X → R) (coherent : X → Prop)
    (quad : ∀ i w x, f i (scale w x) = w^2*f i x)
    (linear : ∀ w x, ell (scale w x) = w*ell x)
    (spin : ∀ x y, coherent x → coherent y → (ell x)^2 = (ell y)^2)
    (roots : ∀ r : R, 0 < r → ∃ w : R, r*w^2=1)
    (x y : X) (p q : R) (hp : 0 < p) (hq : 0 < q) (ne : p ≠ q)
    (hx : ell x=1) (hy : ell y=1) (fx : ∀ i, f i x=p) (fy : ∀ i, f i y=q) :
    ∃ z, ¬coherent z ∧ ∀ i, f i z=1 := by sorry

theorem star_term (p a b z A B : R) (ratio : z*b = a) :
    (4-2*p)*(-2*a)*(B-A)-4*p*(a*z*B-a*A) =
      8*a*(A-B)-4*p*z*(a-b)*B := by sorry

theorem strict_term (u p z d B : R) (hu : u < 0) (hp : 0 < p) (hz : 0 < z)
    (hd : 0 < d) (hb : 0 < B) : 8*u-4*p*z*d*B < 0 := by sorry

theorem no_flip (l : List R) (h : ∀ x ∈ l, x ≤ 0) (zero : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by sorry

theorem axial_branch (f mf u mu : R) (h : f+2*u=0) (hm : mf+2*mu=0) :
    2*(u-mu) = -(f-mf) := by sorry

theorem gap_adj (l s d a : R) (_hl : 0 < l) (ht : l < 1)
    (ha : a=14*l-12 ∨ a=12-14*l)
    (hs : s+d=1) (hc : (2-a)*s=(31-31*l)*d) :
    0 ≤ s ∧ s ≤ 2 ∧ -1 ≤ d ∧ d ≤ 1 := by sorry

theorem chord_adj (l d a : R) (_hl : 0 < l) (ht : l < 1)
    (ha : a=14*l-12 ∨ a=12-14*l)
    (hc : (32-31*l)*d= -a) : -2 ≤ d ∧ d ≤ 2 := by sorry

theorem fourths (l s d a : R) (hl : 0 < l) (ht : l < 1)
    (ha : a=14*l-12 ∨ a=12-14*l)
    (he : (32-28*l)*d= -a*s) (hz : s^2=1+3*l*d^2) :
    d^2 ≤ 1 ∧ s^2 ≤ 4 := by sorry

theorem low (l g : R) (hl : 0 < l) (hg : 0 < g) (ht : g ≤ l) :
    (2+g)*(1-3*l) < 2*(1-g) := by sorry

theorem high (l g : R) (hl : l < 1) (hg : 0 < g) :
    (2+g)*(3*l-1) < 1+3*l+2*g := by sorry

end CentralLine
