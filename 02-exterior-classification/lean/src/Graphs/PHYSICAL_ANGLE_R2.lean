import TOD4_REAL_GRAPH_CONORMAL
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Pointwise Lorentz geometry for the weighted maximal-graph angle
estimate: exact tangential gradient, and coordinate size of the
actual unit normal and all actual unit graph tangent vectors. -/
namespace EMClassification.Tod4
open scoped Manifold BigOperators
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem graphTilt_tangential_decompose
    (g : MetricField M) (hLor : LorentzSignature g)
    (x : M) (n V : TVec x) (hn : g x n n = -1) (hV : g x V V = -1) :
    let v := -g x n V
    let W := V - v • n
    g x n W = 0 ∧ g x W W = v^2-1 := by
  let v := -g x n V
  let W := V - v • n
  have hs : g x V n = g x n V := actualMetric_symmetry g hLor x V n
  constructor
  · change g x n (V-v • n) = 0
    simp only [map_sub,map_smul,smul_eq_mul,hn]
    unfold v
    ring
  · change g x (V-v • n) (V-v • n) = v^2-1
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hn,hV,hs]
    unfold v
    ring

theorem graphTemporalGradient_squared
    (g : MetricField M) (hLor : LorentzSignature g)
    (x : M) (n V : TVec x) (α : ℝ) (hn : g x n n = -1) (hV : g x V V = -1) :
    let v := -g x n V
    let gradTan := (-α) • (V - v • n)
    g x n gradTan = 0 ∧ g x gradTan gradTan = α^2*(v^2-1) := by
  let v := -g x n V
  let W := V-v • n
  obtain ⟨h₁,h₂⟩ := graphTilt_tangential_decompose g hLor x n V hn hV
  change g x n W = 0 at h₁
  change g x W W = v^2-1 at h₂
  constructor
  · change g x n ((-α) • W) = 0
    simp only [map_smul,smul_eq_mul,h₁,mul_zero]
  · change g x ((-α) • W) ((-α) • W) = _
    simp only [map_smul,smul_apply,smul_eq_mul,h₂]
    ring

def graphMinkowskiPair (A B : SpaceTimeModel) : ℝ :=
  -(A 0*B 0) + ∑ i : Ix3, A i.succ*B i.succ

theorem trueGraphFrame_normal_tangent_sizes
    (A B : SpaceTimeModel)
    (hA : graphMinkowskiPair A A = -1)
    (hB : graphMinkowskiPair B B = 1)
    (hAB : graphMinkowskiPair A B = 0)
    (hv : 0 < A 0) :
    1 ≤ A 0 ∧ ‖A‖^2 = 2*(A 0)^2-1 ∧ ‖B‖^2 ≤ 2*(A 0)^2-1 := by
  let SA := ∑ i : Ix3, (A i.succ)^2
  let SB := ∑ i : Ix3, (B i.succ)^2
  have hSA : SA = (A 0)^2-1 := by
    have q := hA
    unfold graphMinkowskiPair at q
    have hh : SA = ∑ i : Ix3, A i.succ*A i.succ := by simp only [SA,pow_two]
    rw [hh,pow_two]
    linarith only [q]
  have hSB : SB = (B 0)^2+1 := by
    have q := hB
    unfold graphMinkowskiPair at q
    have hh : SB = ∑ i : Ix3, B i.succ*B i.succ := by simp only [SB,pow_two]
    rw [hh,pow_two]
    linarith only [q]
  have hDot : (∑ i : Ix3, A i.succ*B i.succ) = A 0*B 0 := by
    unfold graphMinkowskiPair at hAB
    linarith only [hAB]
  have hCs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Ix3 => A i.succ) (fun i : Ix3 => B i.succ)
  change (∑ i : Ix3, A i.succ*B i.succ)^2 ≤ SA*SB at hCs
  rw [hDot,mul_pow,hSA,hSB] at hCs
  have hV2 : (B 0)^2 ≤ (A 0)^2-1 := by nlinarith only [hCs]
  have hSA0 : 0 ≤ SA := Finset.sum_nonneg fun i _ => sq_nonneg (A i.succ)
  have h1 : 1 ≤ A 0 := by
    by_contra! hh
    have hq : (A 0)^2 < 1^2 := (sq_lt_sq₀ hv.le zero_le_one).mpr hh
    linarith only [hSA,hSA0,hq]
  refine ⟨h1,?_,?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    change (A 0)^2+SA = _
    rw [hSA]
    ring
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    change (B 0)^2+SB ≤ _
    rw [hSB]
    linarith only [hV2]

theorem trueGraphFrame_angle_sizes
    (g : MetricField M) (x : M) (n e V : TVec x) (A : TVec x ≃L[ℝ] SpaceTimeModel)
    (hFrame : ∀ u v, g x u v = graphMinkowskiPair (A u) (A v))
    (hV : A V = eAxis 0) (hn : g x n n = -1) (he : g x e e = 1)
    (hTan : g x n e = 0) (hFuture : 0 < -g x n V) :
    let v := -g x n V
    1 ≤ v ∧ ‖A n‖^2 = 2*v^2-1 ∧ ‖A e‖^2 ≤ 2*v^2-1 := by
  have hv : -g x n V = A n 0 := by
    rw [hFrame,hV]
    simp only [graphMinkowskiPair, show eAxis 0 0 = 1 from rfl, mul_one]
    have he0 (i : Ix3) : eAxis 0 i.succ = 0 := by
      change (if i.succ = 0 then 1 else 0) = 0
      simp
    simp only [he0,mul_zero,Finset.sum_const_zero,add_zero,neg_neg]
  simpa only [← hv] using trueGraphFrame_normal_tangent_sizes (A n) (A e)
    ((hFrame n n).symm.trans hn) ((hFrame e e).symm.trans he)
    ((hFrame n e).symm.trans hTan) (hv ▸ hFuture)

theorem originalGraphTraceShift_of_killing
    (g : MetricField M) (x : M) (n : TVec x) (L : ℝ) (l : Ix3 → ℝ)
    (e dT dN dZ : Ix3 → TVec x)
    (hOrth : ∀ i, g x n (e i) = 0)
    (hKilling : ∀ i, g x (dT i) (e i) = 0)
    (hDerivative : ∀ i, dT i = l i • n + L • dN i + dZ i) :
    (∑ i : Ix3, g x (dZ i) (e i)) = -L * ∑ i : Ix3, g x (dN i) (e i) := by
  have h (i : Ix3) : g x (dZ i) (e i) = -L*g x (dN i) (e i) := by
    have hh := hKilling i
    rw [hDerivative i] at hh
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hOrth,mul_zero,zero_add] at hh
    linarith only [hh]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphTemporalGradient_squared
#print axioms EMClassification.Tod4.trueGraphFrame_angle_sizes
#print axioms EMClassification.Tod4.originalGraphTraceShift_of_killing