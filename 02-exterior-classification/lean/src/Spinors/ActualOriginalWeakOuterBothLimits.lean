import integration_tod3.SpinActualOuterOriginalWeakGeometryScalars
import integration_tod3.SpinActualOuterRegisteredMetricShiftLimits
import integration_tod3.SpinActualOuterWeakGraphDensity

/-! One actual moving-sphere receipt for the weighted compact-spin
argument. Original ADM/charge/scalar jets, stationary orbit metric,
same graph pressure and same Maxwell fields supply both required
limits without assuming the final strong growing-test asymptotics. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Metric MeasureTheory Tod4 SpinClifford RestHarmonic RestNewton
  SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000

theorem actual_outer_same_moving_ray_dir3
    {x : ℝ→SpaceModel} (rad : ∀ᶠ r in atTop,‖x r‖=r) :
    let θ := fun r : ℝ=>r⁻¹ • x r
    ∀ᶠ r in atTop,r • θ r=x r ∧ (∀ i,|θ r i|≤1) ∧ sq3 (θ r).ofLp=1 := by
  intro θ
  filter_upwards [rad,eventually_gt_atTop (0:ℝ)] with r eq r₀
  have V : ‖θ r‖=1 := by
    change ‖r⁻¹ • x r‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r₀),eq,inv_mul_cancel₀ r₀.ne']
  refine ⟨?_,fun i=>?_,?_⟩
  · change r • (r⁻¹ • x r)=x r
    rw [smul_smul,mul_inv_cancel₀ r₀.ne',one_smul]
  · simpa only [Real.norm_eq_abs,V] using PiLp.norm_apply_le (θ r) i
  · have L := EuclideanSpace.real_norm_sq_eq (θ r)
    rw [V,one_pow] at L
    simpa only [sq3,dot3,Fin.sum_univ_three,pow_two] using L.symm

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_original_normalized_graph_has_both_true_Dirac_outer_limits
    {O : Set SpaceTimeModel} {C : RestActualStationaryChart O} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ y : SpaceModel,S<‖y‖ → restTimeWrittenSlice τ y∈O)
    (Mass : ℝ) (M₀ : 0<Mass)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 Mass))
    (rcharge : ℝ) (charge : S<rcharge) (charge₀ : 0<rcharge)
    (p : M) (ES Z : RestActualSpatialDivergenceField A)
    (x : ℝ→SpaceModel) (rad : ∀ᶠ r in atTop,‖x r‖=r)
    (u : SpaceModel) (u₀ : ‖u‖=1)
    (slot : ℝ→ActualPairSlot) (Eu shift : ℝ→V3) (Λ w : ℝ→ℝ)
    (G : ℝ→Matrix Ix3 Ix3 ℝ) (V v : ℝ→V3) (Xcart : ℝ→V3) :
    let Cu := C.toActualMassUnits Mass M₀
    let Qu := Q.toActualMassUnits Mass M₀
    let Ernst := fun y=>Cu.ernst Qu.ψ (restTimeWrittenSlice (τ/Mass) y)
    let Φ := fun y=>Cu.complexPotential (restTimeWrittenSlice (τ/Mass) y)
    let P := fun y=>(actualWeakErnstP Ernst y).re
    let b := fun y=> -(actualWeakErnstP Ernst y).im
    let a := fun y=>(actualWeakErnstC Ernst Φ y).re
    let j := fun y=>(actualWeakErnstC Ernst Φ y).im
    let γ := fun r=>restMassSameWrittenGamma Cu (τ/Mass) (x r)
    let h := A.metric p
    (∀ᶠ r in atTop,x r∈(A.chart p).target ∧ 0<Λ r ∧ Λ r≤(slot r).n ∧
      (slot r).p=P (x r) ∧ (slot r).a=a (x r) ∧ (slot r).j=j (x r) ∧
      (Λ r)^2=(P (x r))^2+(b (x r))^2+(a (x r))^2+(j (x r))^2-1) →
    (∀ᶠ r in atTop,(∀ i j,G r i j=G r j i) ∧
      (∀ v : V3,v≠0→0<spinPhysicalQuadratic (G r) v) ∧ (G r).mulVec (v r)=V r ∧
      (∀ i j,Λ r^2*G r i j=γ r i j ∧ h (x r) i j=G r i j-V r i*V r j) ∧
      (slot r).n=Λ r*w r ∧ (1-dot3 (V r) (v r))*w r^2=1) →
    (∀ᶠ r in atTop,(∀ i j,h (x r) i j=h (x r) j i) ∧
      (∀ v : V3,v≠0→0<spinPhysicalQuadratic (h (x r)) v) ∧
      shift r=(actualSpinCoframe (h (x r))).mulVec (Xcart r) ∧
      spinPhysicalQuadratic (h (x r)) (Xcart r)-(slot r).n^2= -(Λ r)^2 ∧
      (ES.vector p (x r)).ofLp=(actualSpinFrame (h (x r))).mulVec (EStar (slot r) (Eu r) (b (x r))) ∧
      (Z.vector p (x r)).ofLp=(actualSpinFrame (h (x r))).mulVec (cross3 (shift r) (slot r).c)) →
    (∀ᶠ r in atTop,actualNativeFrameD h P (x r)=(slot r).n • Eu r-cross3 (shift r) (slot r).magnetic ∧
      actualNativeFrameD h b (x r)=(-(slot r).n) • (slot r).magnetic-cross3 (shift r) (Eu r) ∧
      actualNativeFrameD h a (x r)=(slot r).n • (slot r).E₁-cross3 (shift r) (slot r).B₁ ∧
      actualNativeFrameD h j (x r)=(-(slot r).n) • (slot r).B₁-cross3 (shift r) (slot r).E₁) →
    Tendsto (fun r=>r^3*actualHorizontalChartDensity h (x r)) atTop (𝓝 1) ∧
    Tendsto (fun r=>actualNativeElectricCoefficient h (actualPhysicalTransportNativeEPlus ES Z p) (x r) (x r))
      atTop (𝓝 2) := by
  intro Cu Qu Ernst Φ P b a j γ h scalar geo field rows
  let m := fun r=>(slot r).m
  let n := fun r=>(slot r).n
  let θ := fun r : ℝ=>r⁻¹ • x r
  let H := fun r=>h (x r)
  have rp : ∀ᶠ r : ℝ in atTop,0<r := eventually_gt_atTop 0
  have mEq : ∀ᶠ r in atTop,m r=P (x r)+1-((a (x r))^2+(j (x r))^2)/2 := by
    filter_upwards [scalar] with r T
    rw [show m r=(slot r).m from rfl,(slot r).m_exact,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1]
  obtain ⟨J,aL,jL,pr,mr,br⟩ :=
    actual_outer_original_same_mass_weak_real_scalar_rows L Q tail Mass M₀ adm rcharge charge charge₀ x rad
  have mr' : Tendsto (fun r=>m r/r) atTop (𝓝 1) := mr.congr' (mEq.mono fun r E=>by
    change (P (x r)+1-((a (x r))^2+(j (x r))^2)/2)/r=m r/r
    rw [E])
  have br' : Tendsto (fun r=>b (x r)/m r) atTop (𝓝 0) := br.congr' (mEq.mono fun r E=>by
    change b (x r)/(P (x r)+1-((a (x r))^2+(j (x r))^2)/2)=b (x r)/m r
    rw [E])
  obtain ⟨Lr,Nr⟩ := actual_outer_lapse_ratios_from_same_real_scalar_rows (P ∘ x) (b ∘ x) (a ∘ x) (j ∘ x)
    Λ m n _ _ pr br' mr' aL jL (by
      filter_upwards [scalar,mEq] with r T M
      exact ⟨T.2.1,T.2.2.2.2.2.2,M,T.2.2.1,(slot r).lapse_compare⟩)
  have gammaLimit : Tendsto γ atTop (𝓝 1) :=
    actual_outer_same_unit_mass_gamma_on_moving_sphere L Mass M₀ x rad u u₀
  have VR := actual_spin_outer_same_rescaled_covector_slope_small id Λ n w G γ V v rp Lr Nr gammaLimit
    (geo.mono fun _ R=>R.2.2.2.2)
    (geo.mono fun _ R=>⟨R.1,R.2.1,R.2.2.1,fun i j=>(R.2.2.2.1 i j).1⟩)
  have HL := actual_outer_same_horizontal_rank_one_scaled_limit id Λ H G γ V rp Lr gammaLimit VR
    (geo.mono fun _ R i j=>⟨(R.2.2.2.1 i j).2,(R.2.2.2.1 i j).1⟩)
  have den := actual_spin_outer_scaled_graph_density_tends_one id Λ γ H V rp Lr gammaLimit VR (by
    filter_upwards [geo] with r R
    intro i j
    obtain ⟨G',H'⟩ := R.2.2.2.1 i j
    change Λ r^2*h (x r) i j=γ r i j-Λ r^2*V r i*V r j
    rw [H',←G']
    ring)
  have Xsmall := actual_outer_same_registered_shift_norm_small id Λ n H Xcart Lr Nr
    (by filter_upwards [rp,field] with r hr T; exact ⟨hr,T.1,T.2.1,T.2.2.2.1⟩)
  have XX : Tendsto (fun r=>sq3 ((n r)⁻¹ • shift r)) atTop (𝓝 0) :=
    Xsmall.congr' (field.mono fun r R=>by
      change sq3 ((n r)⁻¹ • (actualSpinCoframe (H r)).mulVec (Xcart r))=sq3 ((n r)⁻¹ • shift r)
      rw [R.2.2.1])
  have data : ∀ᶠ r in atTop,0<r ∧ x r∈(A.chart p).target ∧ 0<(slot r).n ∧
      (∀ i j,h (x r) i j=h (x r) j i) ∧
      (∀ v : V3,v≠0→0<spinPhysicalQuadratic (h (x r)) v) ∧
      (ES.vector p (x r)).ofLp=(actualSpinFrame (h (x r))).mulVec (EStar (slot r) (Eu r) (b (x r))) ∧
      (Z.vector p (x r)).ofLp=(actualSpinFrame (h (x r))).mulVec (cross3 (shift r) (slot r).c) := by
    filter_upwards [rp,scalar,field] with r hr S F
    exact ⟨hr,S.1,S.2.1.trans_le S.2.2.1,F.1,F.2.1,F.2.2.2.2.1,F.2.2.2.2.2⟩
  have D := actual_outer_same_moving_ray_dir3 rad
  have JR (i : Ix3) : Tendsto (fun r=>graphDir (endUnitAxis i) P (x r)-θ r i) atTop (𝓝 0) :=
    (J i).1.congr' (Eventually.of_forall fun r=>by
      change graphDir (endUnitAxis i) P (x r)-x r i/r=graphDir (endUnitAxis i) P (x r)-(r⁻¹*x r i)
      exact congrArg (fun t : ℝ=>graphDir (endUnitAxis i) P (x r)-t) (by rw [div_eq_mul_inv,mul_comm]))
  have NN : Tendsto (fun r=>id r/(slot r).n) atTop (𝓝 1) := by
    have T := Nr.inv₀ (one_ne_zero : (1:ℝ)≠0)
    simp only [inv_div,inv_one] at T
    change Tendsto (fun r=>r/n r) atTop (𝓝 1)
    exact T
  have EL := actual_outer_true_marked_EPlus_weak_radial_limit p x θ id slot Eu shift (b ∘ x)
    P b a j ES Z data rows HL NN
    XX JR (fun i=>(J i).2.1) (fun i=>(J i).2.2.1) (fun i=>(J i).2.2.2)
    (D.mono fun _ h=>h.2.1) (D.mono fun _ h=>h.2.2) _ _
    (aL.congr' (scalar.mono fun _ q=>q.2.2.2.2.1.symm))
    (jL.congr' (scalar.mono fun _ q=>q.2.2.2.2.2.1.symm)) br'
  exact ⟨den,EL.congr' (D.mono fun r E=>by rw [show id r • θ r=x r from E.1])⟩

#print axioms actual_outer_same_moving_ray_dir3
#print axioms actual_original_normalized_graph_has_both_true_Dirac_outer_limits
end
end EMClassification.Tod3.SpinEnd