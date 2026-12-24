
import C30RTod5TheUnchangedFilledStationaryRoomPaysTheActualNormalizedContactZeroGermR4
import C30RSeatHorizontalNativeSmoothData

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The actual open chart in the unchanged region of the filling
retains all times and the original conformal price. The formula is
independent of which smooth solution is later evaluated in the
same chart. No contact or arbitrary weak-source datum is stored. -/
def C30RTod5TrueUnchangedComparisonRoom
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (L : ℝ→B→ℝ) (s : ℝ) (b : B) : Prop :=
  ∃ (p : C30RBase H) (O : Set SpaceModel),IsOpen O ∧ A.chart b b∈O ∧ O⊆(A.chart b).target ∧
    ∀ y∈O,∀ v : ℝ,
      let z := actualAxisRepack.symm (v,y)
      c30rInsideSource H p z ∧ c30rOriginalF H (c30rSourceRoom D p z)<1 ∧
      F.G s b y=c30rGSharpFromOriginal D Q p s z ∧
      L s ((A.chart b).symm y)=c30rSourceL D Q p s z

/-- The contact part of the closed-parameter step on its original
comparison core. The boundary price comes from the true centered
base lapse of the same solution, while at every actual interior
zero the uncut chart supplies the original stationary Maxwell
contact equation. No additional continuation zero-germ hypothesis
is required. The only boundary comparison still needed is the
actual lapse tolerance on the selected physical spheres. -/
theorem c30rTod5_the_actual_unchanged_rooms_and_same_rim_lapses_discharge_the_contact_at_parameter_limit
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (L : ℝ→B→ℝ) (u : B→ℝ) (δ s η : ℝ)
    (δ₀ : 0<δ) (hs : s∈Icc δ 1) (η₀ : 0≤η) (small : 2*η+η^2<δ*(1+δ)^3/4)
    (sm : ∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
    (press : (F.nativeSharp s).pressureAdmissible 0 u)
    (max : actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0)
    (K : Set B) (Kc : IsClosed K)
    (rooms : ∀ x∈K,C30RTod5TrueUnchangedComparisonRoom D Q F L s x)
    (rim : ∀ x∈frontier K,
      let P := actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm)
      let N_b := (L s x)^(1/3:ℝ)/Real.sqrt P
      |N_b-(1+s)/2|≤η ∨ |N_b|≤η) :
    let q := c30rTod5NativeSharpContactGap F L s u
    (∀ x∈K,0≤q x)→
    ContinuousOn q K ∧ (∀ x∈frontier K,0<q x) ∧
      ∀ x∈interior K,q x=0→q=ᶠ[𝓝 x](fun _=>0) := by
  intro gap nonneg
  by_cases s₁ : s=1
  · subst s
    have m : gap=(fun _=>4) := by
      funext x
      change (1+(1:ℝ))^4/4-(1-(1:ℝ)^2)*(L 1 x)^((2:ℝ)/3)/
        actualFillingCenteredNativePressure A (F.nativeSharp 1) 0 x (u∘(A.chart x).symm)=4
      norm_num
    rw [m]
    exact ⟨continuous_const.continuousOn,(fun _ _=>by norm_num),(fun _ _ h=>by norm_num at h)⟩
  have sc : s∈Ico (0:ℝ) 1 := ⟨δ₀.le.trans hs.1,lt_of_le_of_ne hs.2 s₁⟩
  have scc : s∈Icc (0:ℝ) 1 := ⟨sc.1,sc.2.le⟩
  have rimPrice (x : B) (hx : x∈frontier K) : 0<gap x := by
    let P := actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm)
    have P₀ : 0<P := press x (A.chart x x) ((A.chart x).map_source (A.memSource x))
    let L₀ := L s x
    let Nb := L₀^(1/3:ℝ)/Real.sqrt P
    have b := c30rTod5_the_actual_comparison_lapse_tolerances_pay_the_required_common_positive_rim_gap
      δ s η Nb δ₀ hs η₀ small (rim x hx)
    have xK : x∈K := by
      have h : x∈closure K := hx.1
      rwa [Kc.closure_eq] at h
    have Lp : 0<L₀ := by
      obtain ⟨p,O,_,ho,_,ex⟩:=rooms x xK
      have h := ex (A.chart x x) ho 0
      have eq := (A.chart x).left_inv (A.memSource x)
      have Lread : L₀=c30rSourceL D Q p s (actualAxisRepack.symm ((0:ℝ),A.chart x x)) := by
        simpa only [eq,L₀] using h.2.2.2
      rw [Lread]
      exact c30rTrueGlobalLPositive Q s scc _ h.2.1
    have e := (c30rTod5_the_original_pressure_and_positive_L_give_the_same_weighted_contact_gap_and_base_lapse
      s L₀ P scc Lp P₀)
    have eq : gap x=(1+s)^4/4-(1-s^2)*Nb^2 := e.2.symm.trans e.1
    rw [eq]
    exact (by positivity : 0<δ*(1+δ)^3/4).trans b
  refine ⟨?_,rimPrice,?_⟩
  · intro x hx
    obtain ⟨p,O,op,yo,sub,read⟩:=rooms x hx
    let a := A.chart x
    let y := a x
    let w := u∘a.symm
    let I := c30rHeightPoint w
    let z := I y
    let G := c30rGSharpFromOriginal D Q p s
    let ℓ := fun y=>c30rSourceL D Q p s (I y)
    let P := fun y=>stationaryGraphPressure G (c30rHeightSlope w) (I y)
    have rg (y : SpaceModel) (Y : y∈O) :=
      read y Y (w y)
    obtain ⟨physical,_⟩:=c30rTod5_the_same_uncut_filling_graph_register_pays_the_original_normalized_contact_zero_germ
      D Q p s sc F L u x sm press max O op sub
      (fun t y hy=>(read y hy t).2.2.1) (fun y hy=>⟨(rg y hy).1,(rg y hy).2.1,(rg y hy).2.2.2⟩)
    have wS : ContDiffAt ℝ ∞ w y := (sm x y (sub yo)).contDiffAt (a.open_target.mem_nhds (sub yo))
    have IS : ContDiffAt ℝ ∞ I y :=
      actualAxisRepack.symm.contDiff.contDiffAt.comp y (wS.prodMk contDiffAt_id)
    have cc (v : SpaceModel) (hv : v∈O) :
        gap (a.symm v)=(1+s)^4/4-(1-s^2)*(ℓ v)^((2:ℝ)/3)/P v := by
      have lp : 0<ℓ v := c30rTrueGlobalLPositive Q s scc _ (rg v hv).2.1
      have e := (c30rTod5_the_original_pressure_and_positive_L_give_the_same_weighted_contact_gap_and_base_lapse
        s (ℓ v) (P v) scc lp (physical v hv).1).2
      exact (physical v hv).2.2.trans e
    have ellZ : ContDiffAt ℝ ∞ (c30rSourceL D Q p s) (I y) :=
      (c30rGenuineSharpMetricAndPricesSmooth D Q p s scc z (rg y yo).1 (rg y yo).2.1).2.2
    have Ls : ContDiffAt ℝ ∞ ℓ y := ellZ.comp y IS
    have Lp : 0<ℓ y := c30rTrueGlobalLPositive Q s scc _ (rg y yo).2.1
    have gD := (c30rRealParameterFderivFormula D Q p z (rg y yo).1 (rg y yo).2.1 s scc).1
    have gJ : MetricJetAt G z := fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp gD i) j
    have wZ : ContDiffAt ℝ ∞ w (c30rSpatialProjection z) :=
      (show c30rSpatialProjection z=y from c30rHeightPoint_spatial w y).symm ▸ wS
    have fd : DifferentiableAt ℝ (c30rHeightSlope w) z :=
      (c30rPhysicalHeightHessianJet w z
        ((wZ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))).1
    have pp : 0<P y := (physical y yo).1
    have pZ : ContinuousAt (stationaryGraphPressure G (c30rHeightSlope w)) (I y) :=
      c30rTrueSharpGraphPressureContinuousAt G (c30rHeightSlope w) z gJ fd pp
    have Pc : ContinuousAt P y := pZ.tendsto.comp IS.continuousAt.tendsto
    have gc : ContinuousAt (gap∘a.symm) y := by
      have eq : gap∘a.symm=ᶠ[𝓝 y]fun y=>(1+s)^4/4-(1-s^2)*(ℓ y)^((2:ℝ)/3)/P y :=
        (op.eventually_mem yo).mono cc
      have c : ContinuousAt (fun y=>(1+s)^4/4-(1-s^2)*(ℓ y)^((2:ℝ)/3)/P y) y :=
        continuousAt_const.sub ((continuousAt_const.mul (Ls.rpow_const_of_ne Lp.ne').continuousAt).div Pc pp.ne')
      exact c.congr_of_eventuallyEq eq
    have aX : x∈a.source := A.memSource x
    have ac : ContinuousAt a x := a.continuousOn.continuousAt (a.open_source.mem_nhds aX)
    have egap : gap=ᶠ[𝓝 x](gap∘a.symm)∘a :=
      (a.open_source.eventually_mem aX).mono (fun i hi=>
        (congrArg gap (a.left_inv hi)).symm)
    have gca : ContinuousAt ((gap∘a.symm)∘a) x := gc.tendsto.comp ac.tendsto
    exact (gca.congr_of_eventuallyEq egap).continuousWithinAt
  · intro x X zx
    obtain ⟨p,O,op,yo,sub,read⟩:=rooms x (interior_subset X)
    let a := A.chart x
    let y := a x
    let w := u∘a.symm
    have sx : x∈a.source := A.memSource x
    have sy : y∈a.target := sub yo
    have back : a.symm y=x := a.left_inv sx
    have cont : ContinuousAt a.symm y :=
      a.symm.continuousOn.continuousAt (a.open_target.mem_nhds sy)
    have V : O∩a.symm ⁻¹' interior K∈𝓝 y :=
      inter_mem (op.mem_nhds yo) (cont.tendsto.eventually (isOpen_interior.mem_nhds (back.symm ▸ X)))
    obtain ⟨U,subU,Uo,yU⟩:=mem_nhds_iff.mp V
    obtain ⟨_,loc⟩:=c30rTod5_the_same_uncut_filling_graph_register_pays_the_original_normalized_contact_zero_germ
      D Q p s sc F L u x sm press max O op sub (fun t y hy=>(read y hy t).2.2.1)
      (fun y hy=>let R:=read y hy (w y);⟨R.1,R.2.1,R.2.2.2⟩)
    have native : c30rTod5NativeSharpContactGap F L s u ((A.chart x).symm y)=0 := by
      change gap (a.symm y)=0
      rw [back]
      exact zx
    have vanish := loc U Uo (fun b hb=>(subU hb).1)
      (fun b hb=>nonneg _ (interior_subset ((subU hb).2))) y yU native
    have ac : ContinuousAt a x := a.continuousOn.continuousAt (a.open_source.mem_nhds sx)
    filter_upwards [ac.tendsto.eventually vanish,a.open_source.mem_nhds sx] with b hb bs
    change gap (a.symm (a b))=0 at hb
    rwa [a.left_inv bs] at hb

#print axioms c30rTod5_the_actual_unchanged_rooms_and_same_rim_lapses_discharge_the_contact_at_parameter_limit
end
end EMClassification.Tod4
