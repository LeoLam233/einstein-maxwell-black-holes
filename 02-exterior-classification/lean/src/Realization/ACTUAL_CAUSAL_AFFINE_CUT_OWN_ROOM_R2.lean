import CAUSAL_POSITIVE_AFFINE_PIECE_R3
import INPUT_FOUNDATION
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Every closed subinterval of a true original causal piece is itself
a true physical piece. The receiving region need only contain the
actual subarc, not the original full arc. -/
namespace EMClassification
open Set Filter Function
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem causal_piece_actual_affine_cut_confined_to_its_own_image
    (g:MetricField M) (V:(x:M)→TVec x) (N:Set M) (c:ℝ→M) {a b:ℝ}
    (a0:0≤a) (ab:a<b) (b1:b≤1) (m:MapsTo c (Icc a b) N)
    (C:ContinuousOn c (Icc (0:ℝ) 1))
    (D:∀t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel c t ∧ FutureCausal g V (c t) (velocity c t)) :
    CausalPieceIn g V N ⟨c a,m ⟨le_rfl,ab.le⟩⟩ ⟨c b,m ⟨ab.le,le_rfl⟩⟩ := by
  let k:=positiveAffineCut a b
  have kd (s:ℝ) : HasDerivAt k (b-a) s := positiveAffineCut_hasDerivAt a b s
  have K : Continuous k := continuous_iff_continuousAt.2 (fun s=>(kd s).continuousAt)
  have kc : MapsTo k (Icc (0:ℝ) 1) (Icc a b) := by
    intro t T
    change a+(b-a)*t∈Icc a b
    have Z := mul_nonneg (sub_nonneg.mpr ab.le) T.1
    have W := mul_le_mul_of_nonneg_left T.2 (sub_nonneg.mpr ab.le)
    exact ⟨by linarith only [Z],by linarith only [W]⟩
  have old : MapsTo k (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := fun _ t=>
    positiveAffineCut_mem_closed a0 ab.le b1 t
  refine ⟨c ∘ k,by simp [k,positiveAffineCut],by simp [k,positiveAffineCut],
    m.comp kc,C.comp K.continuousOn old,?_⟩
  intro t T
  obtain ⟨d,h⟩ := D (k t) (positiveAffineCut_mem_open a0 ab b1 T)
  refine ⟨d.comp t (kd t).differentiableAt.mdifferentiableAt,?_⟩
  rw [velocity_positiveAffineCut c a b t d]
  change g (c (k t)) ((b-a) • velocity c (k t)) ((b-a) • velocity c (k t))≤0 ∧
    g (c (k t)) ((b-a) • velocity c (k t)) (V (c (k t)))<0
  simp only [map_smul,smul_apply,smul_eq_mul]
  have z : 0<b-a := sub_pos.mpr ab
  exact ⟨mul_nonpos_of_nonneg_of_nonpos z.le (mul_nonpos_of_nonneg_of_nonpos z.le h.1),
    mul_neg_of_pos_of_neg z h.2⟩

theorem actual_physical_piece_clock_strictMonoOn
    (T v:ℝ→ℝ) (C:ContinuousOn T (Icc (0:ℝ) 1))
    (D:∀t∈Ioo (0:ℝ) 1,HasDerivAt T (v t) t ∧ 0<v t) :
    StrictMonoOn T (Icc (0:ℝ) 1) := by
  intro a A b B ab
  have hI : Icc a b⊆Icc (0:ℝ) 1 := Icc_subset_Icc A.1 B.2
  have oI : Ioo a b⊆Ioo (0:ℝ) 1 := fun s S=>⟨A.1.trans_lt S.1,S.2.trans_le B.2⟩
  obtain ⟨s,S,E⟩ := exists_deriv_eq_slope T ab (C.mono hI)
    (fun s S=>(D s (oI S)).1.differentiableAt.differentiableWithinAt)
  have d : 0<deriv T s := ((D s (oI S)).1.deriv).symm ▸ (D s (oI S)).2
  rw [E] at d
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ab)).1 d)

end
end EMClassification
#print axioms EMClassification.causal_piece_actual_affine_cut_confined_to_its_own_image
#print axioms EMClassification.actual_physical_piece_clock_strictMonoOn
