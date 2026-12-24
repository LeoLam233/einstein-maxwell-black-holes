import TOD4_TOD5_GRAPH_ACTUAL_DEGENERATE_GRAPH_COROTATION_KEEPS_SAME_ANGULAR_METRIC_AND_TRUE_VERTICAL_R3
import TOD4_DEGENERATE_END_ACTUAL_NH_GENERAL_PRESSURE_LAPSE_R2

open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the corotating fixed-ratio chart the true stationary
field has time column e and angular column C(Y)+eyW'. This
is the original field after the actual angular change of
labels, including at any angular zero. -/
theorem actualGraph_true_scaled_stationary_field_has_its_actual_corotating_clock_and_angular_columns
    (Φ : ℝ×E→E) (q : actualNHSpacetimePhase E)
    (D : ℝ×E→L[ℝ]E) (J : HasFDerivAt Φ D (q.2.1*q.1,q.2.2))
    (C : E→L[ℝ]E) (W' Y : E) (time : D (1,0)=W') (ang : ∀ w,D (0,w)=C w)
    (e : ℝ) :
    fderiv ℝ (actualGraphDegenerateCorotatingAngularPhase Φ) q (e,0,Y)=
      (e,0,C Y+(e*q.2.1)•W') := by
  rw [actualGraph_degenerate_native_angular_phase_has_its_true_joint_derivative Φ q D J C W' time ang]
  simp only [mul_zero,zero_add,mul_comm q.2.1 e]

/-- Evaluation of the actual graph conormal in the same original
stationary field. Once the actual own graph's first scaled jets
are small and the physical graph conormal has its positive
squared-length margin, this yields the proper lapse estimate
uniformly on all angular labels, not just a zero label. -/
theorem actualGraph_true_degenerate_cylindrical_lapse_is_bounded_by_same_scaled_height_first_jet
    (g : (actualNHSpacetimePhase E)→L[ℝ](actualNHSpacetimePhase E)→L[ℝ]ℝ)
    (u : ℝ×E→ℝ) (y : ℝ×E) (Du : DifferentiableAt ℝ u y)
    (n : actualNHSpacetimePhase E) (A e P m K M b ε : ℝ)
    (A0 : 0<A) (e0 : 0≤e) (m0 : 0<m) (mP : m≤Real.sqrt P)
    (eb : e≤ε) (K0 : 0≤K) 
    (Y W : E) (rg : |y.1|≤b) (eone : e≤1)
    (YM : ‖Y‖≤M) (WM : ‖W‖≤M)
    (DuBound : ‖fderiv ℝ u y‖≤K*ε)
    (own : ∀ v : actualNHSpacetimePhase E,
      -g n v=fderiv ℝ (fun w : actualNHSpacetimePhase E=>w.1-u w.2) (u y,y) v/Real.sqrt P) :
    |-g n (A•((e,0,Y+(e*y.1)•W):actualNHSpacetimePhase E))|≤A*(1+K*(M+b*M))*ε/m := by
  let l := fderiv ℝ u y
  let z := Y+(e*y.1) • W
  have D : HasFDerivAt (fun w : actualNHSpacetimePhase E=>w.1-u w.2)
    (ContinuousLinearMap.fst ℝ ℝ (ℝ×E)-l.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×E))) (u y,y) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ×E)).hasFDerivAt.sub
      (Du.hasFDerivAt.comp (u y,y) (ContinuousLinearMap.snd ℝ ℝ (ℝ×E)).hasFDerivAt)
  have zB : ‖z‖ ≤M+b*M := by
    have f : |e*y.1|≤b := by
      rw [abs_mul,abs_of_nonneg e0]
      exact (mul_le_of_le_one_left (abs_nonneg _) eone).trans rg
    have b0 : 0≤b := (abs_nonneg _).trans rg
    calc
      _ ≤ ‖Y‖+‖(e*y.1)•W‖ := norm_add_le _ _
      _ = ‖Y‖+|e*y.1| * ‖W‖ := by rw [norm_smul,Real.norm_eq_abs]
      _ ≤ _ := add_le_add YM (mul_le_mul f WM (norm_nonneg _) b0)
  have L : |l (0,z)| ≤K*ε*(M+b*M) := by
    rw [←Real.norm_eq_abs]
    have V : ‖((0,z):ℝ×E)‖≤M+b*M := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg z)]
      exact zB
    exact (l.le_opNorm _).trans (mul_le_mul DuBound V (norm_nonneg _) (mul_nonneg K0 (e0.trans eb)))
  have read : -g n (A•((e,0,z):actualNHSpacetimePhase E))=
      A*(e-l (0,z))/Real.sqrt P := by
    rw [own,D.fderiv,map_smul,smul_eq_mul]
    rfl
  change |-g n (A•((e,0,z):actualNHSpacetimePhase E))|≤_
  rw [read,abs_div,abs_mul,abs_of_pos A0,abs_of_pos (m0.trans_le mP)]
  have h : |e-l (0,z)|≤(1+K*(M+b*M))*ε := by
    calc
      _ ≤ |e|+|l (0,z)| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le e (-l (0,z))
      _ ≤ ε+K*ε*(M+b*M) := by rw [abs_of_nonneg e0]; exact add_le_add eb L
      _ = _ := by ring
  have X : A*(1+K*(M+b*M))*ε=A*((1+K*(M+b*M))*ε) := by ring
  rw [X]
  exact (div_le_div_iff_of_pos_right (m0.trans_le mP)).mpr (mul_le_mul_of_nonneg_left h A0.le) |>.trans
    (div_le_div_of_nonneg_left (mul_nonneg A0.le ((abs_nonneg _).trans h)) m0 mP)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_true_scaled_stationary_field_has_its_actual_corotating_clock_and_angular_columns
#print axioms EMClassification.Tod4.actualGraph_true_degenerate_cylindrical_lapse_is_bounded_by_same_scaled_height_first_jet





