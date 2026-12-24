import TOD4_TOD5_S1_ACTUAL_ONE_COMPACT_SECOND_CLOCK_PRICE_SELECTS_A_SINGLE_SINH_PARAMETER_AND_POSITIVE_SMALL_SCALE
import TOD4_TOD5_S1_ACTUAL_THE_SAME_NATIVE_METRIC_AND_OBSERVER_LIPSCHITZ_PRICES_PAY_THE_MOVED_CONE_FOR_INWARD_SMOOTHING_R4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 4600000 in
/-- At every genuine differentiability point of the same
weak physical graph, the same two constants select one
sinh deformation. The displacement remains inside the
actual buffered rectangle, the new cone is the physical
cone at the moved point, and the common time vector (1,0)
has conormal evaluation exactly one. -/
theorem actualS1_the_certified_common_sinh_parameters_pay_the_same_physical_margin_in_this_receiving_room
    (Y : Set E) (U : Set (ℝ×E)) (s : E→ℝ) (τ : ℝ×E→ℝ)
    (g : (ℝ×E)→(ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ)
    (C : NNReal) (gL : LipschitzOnWith C g U)
    (c κ δ B T a ε L : ℝ) (c₀ : 0<c) (κ₀ : 0<κ) (δ₀ : 0<δ)
    (a₀ : 0<a) (ε₀ : 0<ε) (L₀ : 0≤L)
    (CL : (C:ℝ)≤2*L*κ) (large : 4*L≤a*c)
    (H : ∀ t b : ℝ,|t|≤T→|b|≤B→
      let d := ε*|Real.sinh (a*t)|
      let k := ε*a*Real.cosh (a*t)
      d≤δ∧(C:ℝ)*d≤κ∧L*d≤1/2∧(1/2:ℝ)≤1-k*b)
    (buffer : ∀ x∈Y,∀ t : ℝ,|t-s x|≤δ→(t,x)∈U)
    (tt : ∀ q∈U,g q (1,0) (1,0)≤0)
    (sym : ∀ q∈U,∀ u v,g q u v=g q v u)
    (cross : ∀ q∈U,∀ u : ℝ×E,‖u‖=1→g q u u≤0→g q u (1,0)≤0→g q u (1,0)≤ -2*κ)
    (time : ∀ x∈Y,DifferentiableAt ℝ τ (s x,x)∧|τ (s x,x)|≤T∧
      |fderiv ℝ τ (s x,x) (1,0)|≤B∧
      ∀ v : ℝ×E,g (s x,x) v v≤0→g (s x,x) v (1,0)<0→c*‖v‖≤fderiv ℝ τ (s x,x) v) :
    let h := WedgeEdge.originalTemporalHeightDeformation s τ a ε;
      (∀ x∈Y,|h x-s x|≤δ)∧
      ∀ x∈Y,DifferentiableAt ℝ s x→
        (∀ v : ℝ×E,g (s x,x) v v≤0→g (s x,x) v (1,0)<0→0≤v.1-fderiv ℝ s x v.2)→
        ∀ v : ℝ×E,‖v‖=1→g (h x,x) v v≤0→g (h x,x) v (1,0)≤0→
          ε*a*c/4≤v.1-fderiv ℝ h x v.2 := by
  intro h
  let e : ℝ×E := (1,0)
  have en : ‖e‖=1 := by simp [e,Prod.norm_def]
  let d (x : E) := ε*|Real.sinh (a*τ (s x,x))|
  have hdist (x : E) : |h x-s x|=d x := by
    have eq : h x-s x= -(ε*Real.sinh (a*τ (s x,x))) := by
      dsimp only [h,WedgeEdge.originalTemporalHeightDeformation]
      ring
    rw [eq,abs_neg,abs_mul,abs_of_pos ε₀]
  have distEq (x : E) : dist (s x,x) (h x,x)=d x := by
    rw [dist_eq_norm,show ((s x,x) : ℝ×E)-(h x,x)=(s x-h x,0) by simp]
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs,abs_sub_comm,hdist]
  have price (x : E) (X : x∈Y) := H (τ (s x,x)) (fderiv ℝ τ (s x,x) e)
    (time x X).2.1 (time x X).2.2.1
  refine ⟨fun x X=>(hdist x).symm ▸ (price x X).1,?_⟩
  intro x X hs weak v Vv Vc Vf
  let q := (s x,x)
  let q' := (h x,x)
  have Q : q∈U := buffer x X (s x) (by simpa only [sub_self,abs_zero] using δ₀.le)
  have Q' : q'∈U := buffer x X (h x) ((hdist x).symm ▸ (price x X).1)
  have tC : LipschitzOnWith 0 (fun _ : ℝ×E=>e) U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p _ p' _
    simp
  have lossLimit : ((C:ℝ)*‖e‖+‖g q'‖*((0:NNReal):ℝ))*dist q q'≤κ := by
    rw [en,show dist q q'=d x from distEq x]
    simpa only [mul_one,NNReal.coe_zero,mul_zero,add_zero] using (price x X).2.1
  obtain ⟨loss,orient⟩ :=
    actualS1_same_native_metric_and_observer_lipschitz_bounds_pay_the_shifted_unit_cone_and_its_future_sign
      U g (fun _=>e) gL tC Q Q' v Vv ‖e‖ ‖g q'‖ κ le_rfl le_rfl κ₀ lossLimit Vc
      (cross q' Q' v Vv Vc Vf)
  have step := actualS1_same_sinh_height_pays_explicit_uniform_margin_on_each_moved_original_unit_state
    s τ x hs (time x X).1 (g q) v e a ε c C κ L 1 a₀ ε₀ c₀ κ₀ L₀ CL zero_le_one
    (by simpa only [mul_one] using large) weak (time x X).2.2.2 (tt q Q) (sym q Q e v) orient Vv
  exact step ((by norm_num : (0:ℝ)≤1/2).trans (price x X).2.2.2)
    (by rwa [show dist q q'=d x from distEq x] at loss)
    (by simpa only [en,mul_one] using (price x X).2.2.1) (by simp [e])

set_option maxHeartbeats 5000000 in
/-- All true receiving charts see the same deformed scalar:
the parameter is selected once from the common compact
prices, before any room or sample point is selected.
This rules out independently chosen local sinh heights on
overlaps, while each chart still uses its own actual metric. -/
theorem actualS1_the_same_numeric_sinh_deformation_is_strict_on_an_entire_original_family_of_receiving_rooms
    {I : Type*} (Y : I→Set E) (U : I→Set (ℝ×E))
    (s : I→E→ℝ) (τ : I→(ℝ×E)→ℝ)
    (g : I→(ℝ×E)→(ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ)
    (C : NNReal) (gL : ∀ i,LipschitzOnWith C (g i) (U i))
    (c κ δ B T : ℝ) (c₀ : 0<c) (κ₀ : 0<κ) (δ₀ : 0<δ) (B₀ : 0≤B) (T₀ : 0≤T)
    (buffer : ∀ i x,x∈Y i→∀ t : ℝ,|t-s i x|≤δ→(t,x)∈U i)
    (tt : ∀ i q,q∈U i→g i q (1,0) (1,0)≤0)
    (sym : ∀ i q,q∈U i→∀ u v,g i q u v=g i q v u)
    (cross : ∀ i q,q∈U i→∀ u : ℝ×E,‖u‖=1→g i q u u≤0→g i q u (1,0)≤0→g i q u (1,0)≤ -2*κ)
    (time : ∀ i x,x∈Y i→DifferentiableAt ℝ (τ i) (s i x,x)∧|τ i (s i x,x)|≤T∧
      |fderiv ℝ (τ i) (s i x,x) (1,0)|≤B∧
      ∀ v : ℝ×E,g i (s i x,x) v v≤0→g i (s i x,x) v (1,0)<0→c*‖v‖≤fderiv ℝ (τ i) (s i x,x) v) :
    ∃ a>0,∃ ε₀>0,∀ ε∈Ioo (0:ℝ) ε₀,∀ i,
      let h := WedgeEdge.originalTemporalHeightDeformation (s i) (τ i) a ε
      (∀ x∈Y i,|h x-s i x|≤δ)∧
      ∀ x∈Y i,DifferentiableAt ℝ (s i) x→
        (∀ v : ℝ×E,g i (s i x,x) v v≤0→g i (s i x,x) v (1,0)<0→0≤v.1-fderiv ℝ (s i) x v.2)→
        ∀ v : ℝ×E,‖v‖=1→g i (h x,x) v v≤0→g i (h x,x) v (1,0)≤0→
          ε*a*c/4≤v.1-fderiv ℝ h x v.2 := by
  let L : ℝ := (C:ℝ)/(2*κ)
  have L₀ : 0≤L := div_nonneg C.property (by positivity)
  have CL : (C:ℝ)≤2*L*κ := by
    have e := div_mul_cancel₀ (C:ℝ) (show (2:ℝ)*κ≠0 by positivity)
    dsimp [L]
    nlinarith only [e]
  obtain ⟨a,a₀,large,ε₀,εp,H⟩ := actualS1_one_uniform_sinh_parameter_and_scale_pay_all_compact_original_height_movement_prices
    c L B C T δ κ c₀ L₀ B₀ C.property T₀ δ₀ κ₀
  refine ⟨a,a₀,ε₀,εp,?_⟩
  intro ε eps i
  exact actualS1_the_certified_common_sinh_parameters_pay_the_same_physical_margin_in_this_receiving_room
    (Y i) (U i) (s i) (τ i) (g i) C (gL i) c κ δ B T a ε L c₀ κ₀ δ₀ a₀ eps.1 L₀ CL large
    (H ε eps) (buffer i) (tt i) (sym i) (cross i) (time i)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_certified_common_sinh_parameters_pay_the_same_physical_margin_in_this_receiving_room


#print axioms EMClassification.Tod4.actualS1_the_same_numeric_sinh_deformation_is_strict_on_an_entire_original_family_of_receiving_rooms
