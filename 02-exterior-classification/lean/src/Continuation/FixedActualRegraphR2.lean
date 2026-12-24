import C30RLead14RegraphPressureR3
import TOD4_TOD5_GRAPH_ACTUAL_ONE_SHARED_REGULAR_OBSERVER_PRICE_PRODUCES_THE_SAME_FIXED_TILTED_REGRAPH_SEQUENCE

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def c30rLead14stationaryOldRepack : (SpaceModel×ℝ)→L[ℝ]SpaceTimeModel :=
  actualAxisRepack.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ SpaceModel ℝ).prod (ContinuousLinearMap.fst ℝ SpaceModel ℝ))

def c30rLead14OldTrueStationaryPair (G : Cov2) (p : SpaceTimeModel) :
    ActualStationaryNativeBilinear :=
  let J := c30rLead14stationaryOldRepack
  (((ContinuousLinearMap.compL ℝ (SpaceModel×ℝ) SpaceTimeModel ℝ).flip J).comp
    ((chartB G p).comp J))

def c30rLead14FixedTiltReadLinear (v : SpaceModel) : (ℝ×SpaceModel)→L[ℝ](SpaceModel×ℝ) :=
  ((ContinuousLinearMap.snd ℝ ℝ SpaceModel)+
    (ContinuousLinearMap.fst ℝ ℝ SpaceModel).smulRight v).prod (ContinuousLinearMap.fst ℝ ℝ SpaceModel)

def c30rLead14FixedTiltRead (v : SpaceModel) (h : ℝ) (q : ℝ×SpaceModel) :
    SpaceModel×ℝ := (0,h)+c30rLead14FixedTiltReadLinear v q

theorem c30rLead14FixedTiltRead_global_derivative (v : SpaceModel) (h : ℝ) (q : ℝ×SpaceModel) :
    fderiv ℝ (c30rLead14FixedTiltRead v h) q=c30rLead14FixedTiltReadLinear v :=
  ((c30rLead14FixedTiltReadLinear v).hasFDerivAt.const_add (0,h)).fderiv

theorem c30rLead14FixedTiltRead_time_axis (v : SpaceModel) :
    c30rLead14FixedTiltReadLinear v (1,0)=(v,1) := by
  apply Prod.ext
  · change (0:SpaceModel)+(1:ℝ) • v=v; simp
  · rfl

theorem c30rLead14FixedTiltRead_space_axis (v x : SpaceModel) :
    c30rLead14FixedTiltReadLinear v (0,x)=(x,0) := by
  apply Prod.ext
  · change x+(0:ℝ) • v=x; simp
  · rfl

def c30rLead14OldGraphEvent (u : SpaceModel→ℝ) (y : SpaceModel) : SpaceTimeModel :=
  actualAxisRepack.symm (u y,y)

def c30rLead14OldGraphSlope (u : SpaceModel→ℝ) : GraphSlopeField :=
  fun z i=>fderiv ℝ u (actualAxisRepack z).2 (endUnitAxis i)

theorem c30rLead14OldGraphSlope_reads (u : SpaceModel→ℝ) (y : SpaceModel) (i : Ix3) :
    c30rLead14OldGraphSlope u (c30rLead14OldGraphEvent u y) i=fderiv ℝ u y (endUnitAxis i) := by
  simp only [c30rLead14OldGraphSlope,c30rLead14OldGraphEvent,actualAxisRepack.apply_symm_apply]

/-- Truly old graph fields, evaluated at the old graph event with its
physical metric. In particular the future time direction in this
record is the tilted one and is not required to be the old Killing T. -/
structure C30RLead14OneActualOldGraphNormalPrice
    (G : Cov2) (u : SpaceModel→ℝ) (v y : SpaceModel) (A B δ : ℝ) : Prop where
  symm : (G (c30rLead14OldGraphEvent u y)).transpose=G (c30rLead14OldGraphEvent u y)
  det : IsUnit (G (c30rLead14OldGraphEvent u y)).det
  pressure : 0<stationaryGraphPressure G (c30rLead14OldGraphSlope u) (c30rLead14OldGraphEvent u y)
  metricPrice : ∀ i l,|G (c30rLead14OldGraphEvent u y) i l|≤A
  normalPrice : actualGraphWrittenCoordinateBound B
    (stationaryGraphNormalCoord G (c30rLead14OldGraphSlope u) (c30rLead14OldGraphEvent u y))
  timePrice : chartB G (c30rLead14OldGraphEvent u y) (actualAxisRepack.symm (1,v))
    (actualAxisRepack.symm (1,v))≤ -δ^2
  frame : ∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
    (∀ a b,chartB G (c30rLead14OldGraphEvent u y) a b=graphMinkowskiPair (F a) (F b))∧
    (0<F (stationaryGraphNormalCoord G (c30rLead14OldGraphSlope u)
      (c30rLead14OldGraphEvent u y)) 0) ∧ 0<F (actualAxisRepack.symm (1,v)) 0

set_option maxHeartbeats 0 in
theorem c30rLead14_true_old_normal_pays_fixed_tilted_graph_witness_prices
    (G : Cov2) (u : SpaceModel→ℝ) (v y : SpaceModel) (A B δ : ℝ)
    (A0 : 0≤A) (B0 : 0≤B) (δ0 : 0<δ)
    (E : C30RLead14OneActualOldGraphNormalPrice G u v y A B δ) :
    let p := c30rLead14OldGraphEvent u y
    let N := stationaryGraphNormalCoord G (c30rLead14OldGraphSlope u) p
    let n := ((actualAxisRepack N).2,(actualAxisRepack N).1)
    let g := c30rLead14OldTrueStationaryPair G p
    let X := c30rLead14FixedTiltReadLinear v
    let P := g n
    (∀ z : SpaceModel,P (z,fderiv ℝ u y z)=0) ∧ 0< -P (0,1) ∧
      δ≤ -P (v,1) ∧ ‖P‖*‖X (1,0)-(v,1)‖≤δ/2 ∧
      ∀ z : SpaceModel,‖P (X (0,z))‖≤16*A*B*‖z‖ := by
  intro p N n g X P
  let K := c30rLead14OldGraphSlope u
  have neq : c30rLead14stationaryOldRepack n=N := by
    change actualAxisRepack.symm (actualAxisRepack N)=N
    exact actualAxisRepack.symm_apply_apply N
  have PP (z : SpaceModel×ℝ) : P z=chartB G p N (actualAxisRepack.symm (z.2,z.1)) := by
    change chartB G p (c30rLead14stationaryOldRepack n) (actualAxisRepack.symm (z.2,z.1))=_
    rw [neq]
  have S : ((G p)⁻¹).transpose=(G p)⁻¹ := by rw [Matrix.transpose_nonsing_inv,E.symm]
  let r := Real.sqrt (stationaryGraphPressure G K p)
  have rp : 0<r := Real.sqrt_pos.mpr E.pressure
  have same (z : ℝ×SpaceModel) : chartB G p N (actualAxisRepack.symm z)=
      -(z.1-fderiv ℝ u y z.2)/r := by
    rw [actualGraph_written_same_physical_normal_lowering G K p E.symm E.det]
    have h : K p=(fun a=>fderiv ℝ u y (endUnitAxis a)) :=
      funext (c30rLead14OldGraphSlope_reads u y)
    rw [h,c30rLead14_actual_graph_conormal_coordinates_read_native_derivative]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z
    rw [PP,same]
    simp
  · rw [PP,same]
    simp only [fderiv_const, map_zero,sub_zero,neg_div,neg_neg]
    exact div_pos zero_lt_one rp
  · rw [PP]
    obtain ⟨F,H,P₀,P₁⟩ := E.frame
    have unit : chartB G p N N= -1 :=
      actualGraph_written_same_physical_normal_is_unit G K p E.symm E.det S E.pressure
    have sym (a b : SpaceTimeModel) : chartB G p a b=chartB G p b a := by
      rw [H a b,H b a]
      unfold graphMinkowskiPair
      simp only [mul_comm]
    exact c30rLead14_actual_future_vertical_has_its_own_uniform_normal_pair_floor G p N
      (actualAxisRepack.symm (1,v)) F H sym unit P₀ P₁ δ δ0 E.timePrice
  · change ‖P‖*‖c30rLead14FixedTiltReadLinear v (1,0)-(v,1)‖≤δ/2
    rw [c30rLead14FixedTiltRead_time_axis,sub_self,norm_zero,mul_zero]
    exact (half_pos δ0).le
  · intro z
    change ‖P (c30rLead14FixedTiltReadLinear v (0,z))‖≤_
    rw [c30rLead14FixedTiltRead_space_axis,PP,Real.norm_eq_abs]
    have C : actualGraphWrittenCoordinateBound ‖z‖ (actualAxisRepack.symm (0,z)) := by
      intro i
      obtain ⟨e,f⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots (0,z)
      cases i using Fin.cases with
      | zero => rw [e,abs_zero]; exact norm_nonneg _
      | succ i =>
        rw [f i]
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    exact actualGraph_observer_bilinear_coordinate_bound G p N (actualAxisRepack.symm (0,z))
      A B ‖z‖ A0 B0 E.metricPrice E.normalPrice C

set_option maxHeartbeats 0 in
/-- The true stationary graph sequence regraphs on one common open
tilted spatial ball, using only its bounded normals and one true future
timelike tilted direction. It does not use a lower bound for the old
Killing lapse. This version consumes the real original metric and
constructs the needed cone inputs rather than listing them as data. -/
theorem c30rLead14_original_maximal_graph_normals_pay_the_same_fixed_affine_regraph
    (u : ℕ→SpaceModel→ℝ) (G : ℕ→Cov2) (O : Set SpaceModel)
    (v : SpaceModel) (a : ℕ→SpaceModel) (b : ℕ→ℝ)
    (x : SpaceModel) (R T A B δ : ℝ)
    (R₀ : 0<R) (T₀ : 0<T) (A0 : 0≤A) (B0 : 0≤B) (δ0 : 0<δ)
    (aLim : Tendsto a atTop (𝓝 x)) (bLim : Tendsto b atTop (𝓝 0))
    (U : ∀ n y,y∈O→ContDiffAt ℝ ∞ (u n) y)
    (maps : MapsTo (Prod.fst∘c30rLead14FixedTiltRead v 0) (Icc (-T) T×ˢball x R) O)
    (roots : ∀ᶠ j in atTop,(c30rLead14FixedTiltRead v 0 (b j,a j)).2=
      u j (c30rLead14FixedTiltRead v 0 (b j,a j)).1)
    (E : ∀ᶠ j in atTop,∀ y∈O,C30RLead14OneActualOldGraphNormalPrice (G j) (u j) v y A B δ) :
    ∃ (ell : NNReal) (r : ℝ),0<r∧∀ᶠ j in atTop,∃ w : SpaceModel→ℝ,
      ContDiffOn ℝ ∞ w (ball x r)∧LipschitzOnWith ell w (ball x r)∧
      a j∈ball x r∧w (a j)=b j∧
      (∀ y∈ball x r,(c30rLead14FixedTiltRead v 0 (w y,y)).2=
        u j (c30rLead14FixedTiltRead v 0 (w y,y)).1∧|w y|<T/2)∧
      ∀ y∈ball x r,∀ s∈Icc (-T/4) (T/4),
        (c30rLead14FixedTiltRead v 0 (s,y)).2=u j (c30rLead14FixedTiltRead v 0 (s,y)).1→s=w y := by
  let X := c30rLead14FixedTiltRead v 0
  let g (j : ℕ) (y : SpaceModel) := c30rLead14OldTrueStationaryPair (G j) (c30rLead14OldGraphEvent (u j) y)
  let NN (j : ℕ) (y : SpaceModel) :=
    stationaryGraphNormalCoord (G j) (c30rLead14OldGraphSlope (u j)) (c30rLead14OldGraphEvent (u j) y)
  let n (j : ℕ) (y : SpaceModel) := ((actualAxisRepack (NN j y)).2,(actualAxisRepack (NN j y)).1)
  let L : NNReal := ⟨16*A*B/(δ/2),div_nonneg (by positivity) (half_pos δ0).le⟩
  have Lx : 16*A*B≤(L:ℝ)*(δ/2) := by
    change 16*A*B≤(16*A*B/(δ/2))*(δ/2)
    rw [div_mul_cancel₀ _ (half_pos δ0).ne']
  have xs : ContDiff ℝ ∞ X := contDiff_const.add (c30rLead14FixedTiltReadLinear v).contDiff
  have xo : MapsTo (Prod.fst∘X) (Icc (0-T) (0+T)×ˢball x R) O := by
    simpa only [zero_sub,zero_add] using maps
  obtain ⟨r,r0,P⟩ := actualGraph_actual_stationary_graph_normals_pay_a_common_tilted_regraph_from_regular_observer_prices
    u O X a b x 0 R T L R₀ T₀ aLim bLim U (fun _ _=>xs.contDiffAt) xo roots
    g n (fun _=>(v,1)) δ (16*A*B) δ0 Lx (by
      filter_upwards [E] with j J q Q
      have y := J (X q).1 (xo Q)
      have p := c30rLead14_true_old_normal_pays_fixed_tilted_graph_witness_prices (G j) (u j) v (X q).1
        A B δ A0 B0 δ0 y
      rw [c30rLead14FixedTiltRead_global_derivative v 0 q]
      exact p)
  refine ⟨L,r,r0,?_⟩
  simpa only [X,sub_zero,zero_sub,zero_add,neg_div] using P

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_old_normal_pays_fixed_tilted_graph_witness_prices
#print axioms EMClassification.Tod4.c30rLead14_original_maximal_graph_normals_pay_the_same_fixed_affine_regraph
