import C30RLead14CompactControl
import TOD4_GRAPH_ACTUAL_TILTED_SAME_UNIT_NORMAL_CHART_TRANSFER_R2
import TOD4_GRAPH_ACTUAL_VERTICAL_SAME_CONORMAL_R6

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section

/-- One can use an honest chart inverse near the actual label while
furnishing a globally continuous auxiliary read for the regraph lemma.
The extension never evaluates the chart inverse outside its own chart. -/
theorem c30rLead14_local_chart_inverse_has_a_global_read_of_the_same_germ
    {Y : Type*} [TopologicalSpace Y]
    (O : Set SpaceModel) (Oo : IsOpen O) (c : SpaceModel) (C : c ∈ O)
    (ψ : SpaceModel → Y) (ψC : ContinuousOn ψ O) :
    ∃ base : SpaceModel → Y, Continuous base ∧ base 0 = ψ c ∧
      (base =ᶠ[𝓝 0] fun y => ψ (c+y)) := by
  obtain ⟨r,r₀,subR⟩ := Metric.isOpen_iff.mp Oo c C
  let d := r/2
  have d₀ : 0 < d := half_pos r₀
  let a (q : SpaceModel) := d/(max d ‖q‖)
  let read (q : SpaceModel) := c + a q • q
  have den (q : SpaceModel) : 0 < max d ‖q‖ := d₀.trans_le (le_max_left _ _)
  have aC : Continuous a :=
    continuous_const.div (continuous_const.max continuous_norm) (fun y => (den y).ne')
  have rC : Continuous read := continuous_const.add (aC.smul continuous_id)
  have rO : MapsTo read univ O := by
    intro q _
    apply subR
    rw [mem_ball,dist_eq_norm,show read q-c=a q • q by dsimp [read]; abel,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (div_nonneg d₀.le (den q).le)]
    have M : a q * ‖q‖ ≤ d := by
      dsimp only [a]
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (den q)).mpr
        (mul_le_mul_of_nonneg_left (le_max_right _ _) d₀.le)
    exact M.trans_lt (half_lt_self r₀)
  refine ⟨ψ ∘ read,ψC.comp_continuous rC (fun y => rO (mem_univ y)),?_,?_⟩
  · simp [read]
  · filter_upwards [ball_mem_nhds (0:SpaceModel) d₀] with y Y'
    have Y : ‖y‖ < d := by simpa only [mem_ball,dist_zero_right] using Y'
    simp [read,a,max_eq_left Y.le,d₀.ne']

/-- Genuine stationary events approaching the chosen center possess
unique explicit centered affine coordinates, tending to (0,0). This
maps the true bad points, not points chosen after the limiting graph. -/
theorem c30rLead14_affine_coordinates_of_the_actual_moving_stationary_events
    {Y : Type*} [PseudoMetricSpace Y]
    (q : ℕ → Y) (u : ℕ → ℝ) (x : Y) (h : ℝ) (v : SpaceModel)
    (hq : Tendsto q atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 h))
    (coord : Y → SpaceModel) (coordC : ContinuousAt coord x)
    (base : SpaceModel → Y) (old : ∀ᶠ n in atTop,base (coord (q n)-coord x)=q n) :
    ∃ (a : ℕ → SpaceModel) (b : ℕ → ℝ),
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,c30rLead14ReadTiltedRoom v base h (b n,a n) = (q n,u n) := by
  let b := fun n => u n-h
  let d := fun n => coord (q n)-coord x
  let a := fun n => d n-b n • v
  have bL : Tendsto b atTop (𝓝 0) := by
    simpa only [b,sub_self] using hu.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => h) atTop (𝓝 h))
  have dL : Tendsto d atTop (𝓝 0) := by
    simpa only [d,sub_self,Function.comp_apply] using (coordC.tendsto.comp hq).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => coord x) atTop (𝓝 (coord x)))
  have aL : Tendsto a atTop (𝓝 0) := by
    simpa only [a,zero_smul,sub_zero] using dL.sub (bL.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)))
  refine ⟨a,b,aL,bL,?_⟩
  filter_upwards [old] with n H
  change (base ((d n-b n • v)+b n • v),h+(u n-h))=(q n,u n)
  exact Prod.ext (by rw [sub_add_cancel]; exact H) (by ring)

/-- The conormal of a smooth true regraph is the exact derivative of the
old defining level divided by its positive vertical derivative. No
nonzero factor is introduced independently. -/
theorem c30rLead14_true_level_derivative_in_its_actual_regraph
    (F : ℝ × SpaceModel → ℝ) (w : SpaceModel → ℝ)
    (S : Set SpaceModel) (SO : IsOpen S) (x : SpaceModel) (X : x ∈ S)
    (W : DifferentiableAt ℝ w x) (G : DifferentiableAt ℝ F (w x,x))
    (eq : ∀ y∈S,F (w y,y)=0) (v : ℝ × SpaceModel) :
    fderiv ℝ F (w x,x) v =
      fderiv ℝ F (w x,x) (1,0) * (v.1 - fderiv ℝ w x v.2) := by
  exact actualGraph_regraph_same_conormal_on_every_real_tangent F w x G W
    ((show ∀ᶠ y in 𝓝 x, y ∈ S from SO.mem_nhds X).mono (fun y Y => eq y Y)) v

set_option maxHeartbeats 0 in
/-- An affine re-graph of the old defining function has the very same
physical unit normal and Killing lapse. The covector scale is computed
from the actual positive derivative in the tilted time direction and
is not an additional interface. -/
theorem c30rLead14_regraph_normal_and_lapse_are_the_old_physical_ones
    (J : (ℝ × SpaceModel) ≃L[ℝ] (ℝ × SpaceModel)) (b : ℝ × SpaceModel)
    (F : ℝ × SpaceModel → ℝ) (w : SpaceModel → ℝ)
    (S : Set SpaceModel) (SO : IsOpen S) (x : SpaceModel) (X : x ∈ S)
    (W : DifferentiableAt ℝ w x)
    (FD : DifferentiableAt ℝ F (b+J (w x,x)))
    (eq : ∀ y∈S,F (b+J (w y,y))=0)
    (K K' : (ℝ × SpaceModel)→L[ℝ](ℝ × SpaceModel)→L[ℝ]ℝ)
    (n n' T T' : ℝ × SpaceModel) (r r' : ℝ) (r₀ : 0<r) (r₀' : 0<r')
    (g : ∀ a b,K' a b=K (J a) (J b))
    (N : ∀ v,K v=0→v=0)
    (normal : ∀ v,K n v= -(fderiv ℝ F (b+J (w x,x)) v)/r)
    (normal' : ∀ v,K' n' v= -(v.1-fderiv ℝ w x v.2)/r')
    (unit : K n n = -1) (unit' : K' n' n' = -1) (sameT : J T'=T)
    (vert : 0 < fderiv ℝ F (b+J (w x,x)) (J (1,0))) :
    J n'=n ∧ -K' n' T'= -K n T := by
  let B : ℝ × SpaceModel → ℝ × SpaceModel := fun q => b+J q
  let L := fderiv ℝ F (b+J (w x,x))
  let c := L (J (1,0))
  let α := (ContinuousLinearMap.fst ℝ ℝ SpaceModel) -
    (fderiv ℝ w x).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  have DB : HasFDerivAt B (J : (ℝ × SpaceModel)→L[ℝ](ℝ×SpaceModel)) (w x,x) :=
    J.hasFDerivAt.const_add b
  have FJ : HasFDerivAt (F ∘ B) (L.comp (J : (ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel))) (w x,x) :=
    HasFDerivAt.comp (f := B) (g := F) (w x,x) FD.hasFDerivAt DB
  have pull (v : ℝ × SpaceModel) : L (J v)=c*α v := by
    have E := c30rLead14_true_level_derivative_in_its_actual_regraph (F∘B) w S SO x X W
      FJ.differentiableAt eq v
    rw [FJ.fderiv] at E
    exact E
  have hc : 0<c := vert
  have scale (v : ℝ × SpaceModel) : α v=c⁻¹*L (J v) := by
    rw [pull,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  exact actualGraph_tilted_unit_normal_and_Killing_lapse_are_same_under_true_chart
    K K' J n n' T T' L α r r' c⁻¹ r₀ r₀' (inv_pos.mpr hc) g N scale normal normal' unit unit' sameT

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_local_chart_inverse_has_a_global_read_of_the_same_germ
#print axioms EMClassification.Tod4.c30rLead14_affine_coordinates_of_the_actual_moving_stationary_events
#print axioms EMClassification.Tod4.c30rLead14_true_level_derivative_in_its_actual_regraph
#print axioms EMClassification.Tod4.c30rLead14_regraph_normal_and_lapse_are_the_old_physical_ones
