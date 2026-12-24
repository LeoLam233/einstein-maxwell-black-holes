import TOD4_GRAPH_ACTUAL_OUTER_SAME_NORMALIZED_REAL_MONOPOLE_LOG_SLOTS_R3
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PARAMETER_FINITE_SLOT_ITERATED_JETS_R2

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

set_option maxHeartbeats 1250000 in
/-- A genuinely complex original field on its physical annulus
has true normalized real Fréchet derivatives of every fixed order,
using its own real and imaginary radial jet budgets. -/
theorem actualOuter_same_normalized_complex_log_monopoles_have_uniform_Frechet_jets
    (f : SpaceModel→ℂ) (μ : ℂ) (R : ℝ) (N : ℕ)
    (FS : ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (re : ∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun z=>(f z).re-restActualPureMonopole μ.re z)) (I.length+2))
    (im : ∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun z=>(f z).im-restActualPureMonopole μ.im z)) (I.length+2)) :
    ∃ T≥2,∃ D≥1,∀ x : SpaceModel,T<‖x‖→
      let P := fun y=>(‖x‖:ℂ)*f (actualGraphOuterDilation x (‖x‖/4) y)
      ContDiffOn ℝ ∞ P (ball (0:SpaceModel) 2) ∧
      ∀ y∈ball (0:SpaceModel) 2,∀ j,1≤j→j≤N→‖iteratedFDeriv ℝ j P y‖≤D^j := by
  have Fr : ContDiffOn ℝ ∞ (fun z=>(f z).re) (restActualExteriorOpen R) :=
    Complex.reCLM.contDiff.comp_contDiffOn FS
  have Fi : ContDiffOn ℝ ∞ (fun z=>(f z).im) (restActualExteriorOpen R) :=
    Complex.imCLM.contDiff.comp_contDiffOn FS
  obtain ⟨A,A2,Br,Br0,rr⟩ := actualOuter_same_normalized_physical_monopole_and_log_remainder_uniform_words
    (fun z=>(f z).re) μ.re R N Fr re
  obtain ⟨B,B2,Bi,Bi0,ri⟩ := actualOuter_same_normalized_physical_monopole_and_log_remainder_uniform_words
    (fun z=>(f z).im) μ.im R N Fi im
  let T := max (max A B) (2*R)
  let K := max Br Bi
  let D := 1+2*(3:ℝ)^N*K
  have K0 : 0≤K := Br0.trans (le_max_left _ _)
  have D1 : 1≤D := le_add_of_nonneg_right (by positivity)
  have T2 : 2≤T := A2.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨T,T2,D,D1,fun x X=>?_⟩
  let r := ‖x‖
  let p := actualGraphOuterDilation x (r/4)
  let U := ball (0:SpaceModel) 2
  let P := fun y=>(r:ℂ)*f (p y)
  have rr0 : 0<r := (by norm_num : (0:ℝ)<2).trans_le (T2.trans X.le)
  have xR : 2*R<r := (le_max_right _ _).trans_lt X
  have pR : MapsTo p U (restActualExteriorOpen R) := fun y Y=>by
    change R<‖p y‖
    have L : r/2≤‖p y‖ := (rest_actual_outer_affine_annulus_comparability x y rr0 Y).1
    linarith only [xR,L]
  have pS : ContDiffOn ℝ ∞ p U := (contDiff_const.add (contDiff_id.const_smul (r/4))).contDiffOn
  have PS : ContDiffOn ℝ ∞ P U := contDiffOn_const.mul (FS.comp pS pR)
  have Hr : (fun y=>(P y).re)=(fun y=>r*(f (p y)).re) := by
    funext y
    simp [P,Complex.mul_re]
  have Hi : (fun y=>(P y).im)=(fun y=>r*(f (p y)).im) := by
    funext y
    simp [P,Complex.mul_im]
  refine ⟨PS,fun y Y j j1 jN=>?_⟩
  have Pj := actualOuter_same_complex_annular_Frechet_jet_from_true_cartesian_words U isOpen_ball P PS
    j y Y K K0
    (fun I Ij=>by rw [Hr]; exact (rr x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt X)
      y Y I (by simpa only [Ij] using jN)).trans (le_max_left _ _))
    (fun I Ij=>by rw [Hi]; exact (ri x (((le_max_right _ _).trans (le_max_left _ _)).trans_lt X)
      y Y I (by simpa only [Ij] using jN)).trans (le_max_right _ _))
  calc
    _≤2*(3:ℝ)^j*K := Pj
    _≤2*(3:ℝ)^N*K := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) jN) (by norm_num)) K0
    _≤D := le_add_of_nonneg_left zero_le_one
    _=D^1 := (pow_one D).symm
    _≤D^j := pow_le_pow_right₀ D1 j1

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_normalized_complex_log_monopoles_have_uniform_Frechet_jets

