import C30RTod5TheFixedSharpFillingProducesTheSameTrueLimitAndMovingPhysicalJetsR3
import C30RTod5TheSameClosedPhysicalFamilyOpensAtBothActualParameterEndpointsR3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B]

/-- Strengthen the same old filled-gluing proof to retain the
actual uniform limit itself, rather than an existentially equal
type of smooth solution. This lets the unchanged comparison
lapses be passed to one global height. -/
theorem c30rTod5_the_same_uniform_height_limit_owns_the_smooth_actual_filled_zero
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (u : ℕ→B→ᵇℝ) (w : B→ᵇℝ) (U : Tendsto u atTop (𝓝 w))
    (x₀ : B) (u0 : ∀ n,u n x₀=0)
    (rooms : ∀ p y,y∈(A.chart p).target→
      Nonempty (C30RLead14PhysicalStationaryLimitGerm A D s u p y)) :
    ContMDiff CutModel RModel ∞ (w:B→ℝ) ∧ w x₀=0 ∧
      D.pressureAdmissible s w ∧ actualFillingCompactADMPhysicalResidual A D s w=0 := by
  have ne (p y) (R : C30RLead14PhysicalStationaryLimitGerm A D s u p y)
      (z : SpaceModel) (Z : z∈R.W) : (w∘(A.chart p).symm) z=R.height z := by
    obtain ⟨i,q,I,Q,H⟩ := R.readHeight z Z
    exact c30rLead14_uniform_height_limit_reads_the_actual_moving_event u w U i I q ((A.chart p).symm z)
      Q (R.height z) H
  have ev (p y) (R : C30RLead14PhysicalStationaryLimitGerm A D s u p y)
      (z : SpaceModel) (Z : z∈R.W) : (w∘(A.chart p).symm)=ᶠ[𝓝 z] R.height :=
    (R.openW.eventually_mem Z).mono (ne p y R)
  have C (p : B) : ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target := by
    intro y Y
    obtain ⟨R⟩ := rooms p y Y
    exact (((R.smooth.contDiffAt (R.openW.mem_nhds R.center)).congr_of_eventuallyEq
      (ev p y R y R.center))).contDiffWithinAt
  have P : D.pressureAdmissible s w := by
    intro p y Y
    obtain ⟨R⟩ := rooms p y Y
    let x := actualFillingNativeADMRead p y
    let v := (w∘(A.chart p).symm)
    have eq : actualFillingNativeGraphSlope A w p x=actualGraphVerticalPhysicalSlope v x := by
      funext j
      exact (actualGraph_same_regraph_actual_slope_in_Appendix_axis v (actualAxisRepack x).2 j).symm
    have ea : actualGraphVerticalPhysicalSlope v x=actualGraphVerticalPhysicalSlope R.height x := by
      unfold actualGraphVerticalPhysicalSlope
      dsimp only [x,actualFillingNativeADMRead]
      rw [ContinuousLinearEquiv.apply_symm_apply,(ev p y R y R.center).fderiv_eq]
    change 0<stationaryGraphPressure (D.metricAt s p) (actualFillingNativeGraphSlope A w p) x
    unfold stationaryGraphPressure
    simp only [eq,ea]
    exact R.strict y R.center
  have Law (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      (∑ j : Ix3,chartDirectional (endUnitAxis j)
      (actualGraphVerticalFrozenJetFlux (D.metricAt s p) j.succ∘actualGraphFullJetDisplay (w∘(A.chart p).symm)) y)=0 := by
    obtain ⟨R⟩ := rooms p y Y
    have eJ : actualGraphFullJetDisplay (w∘(A.chart p).symm) =ᶠ[𝓝 y] actualGraphFullJetDisplay R.height :=
      (R.openW.eventually_mem R.center).mono (fun z Z=>by
        simp only [actualGraphFullJetDisplay,ne p y R z Z,(ev p y R z Z).fderiv_eq])
    rw [←R.divZero y R.center]
    apply Finset.sum_congr rfl
    intro i _
    let K := actualGraphVerticalFrozenJetFlux (D.metricAt s p) i.succ
    exact congrArg (fun F : SpaceModel→L[ℝ]ℝ=>F (endUnitAxis i))
      ((eJ.fun_comp K).fderiv_eq)
  refine ⟨?_,?_,P,c30rLead14_the_actual_local_stationary_jet_equations_pay_the_global_unprojected_residual
    A D s w (fun p=>(C p).of_le (by simp)) P Law⟩
  · intro x
    have this : ContMDiffOn 𝓘(ℝ,SpaceModel) RModel ∞ (w∘(A.chart x).symm) (A.chart x).target :=
      contMDiffOn_iff_contDiffOn.mpr (C x)
    have W := this.comp (hq x) (fun z Z=>(A.chart x).map_source Z)
    have E : ContMDiffOn CutModel RModel ∞ (w:B→ℝ) (A.chart x).source :=
      W.congr (fun z Z=>congrArg w ((A.chart x).left_inv Z).symm)
    exact E.contMDiffAt ((A.chart x).open_source.mem_nhds (A.memSource x))
  · have H : Tendsto (fun n=>u (id n) ((fun _=>x₀) n)) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(u0 n).symm))
    exact c30rLead14_uniform_height_limit_reads_the_actual_moving_event u w U id tendsto_id
      (fun _=>x₀) x₀ tendsto_const_nhds 0 H


variable [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

/-- The native full first jet of the same height yields the actual
centered pressure on the stationary filled product. Only its
metric's inverse and the genuinely written conormal enter. -/
private theorem c30rTod5_centered_true_filled_pressure_is_the_retained_full_jet
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (p : B) (h : B→ℝ) :
    actualFillingCenteredNativePressure A D 0 p (h∘(A.chart p).symm)=
      actualGraphNativeFullJetPressure (D.metricAt 0 p)
        (actualGraphFullJetDisplay (h∘(A.chart p).symm) (A.chart p p)) := by
  rw [c30rLead14_the_original_stationary_jet_pressure_reads_the_same_normalized_clock]
  change stationaryGraphPressure (D.metricAt 0 p) (actualFillingNativeGraphSlope A h p)
      (actualFillingNativeADMRead p (A.chart p p))=_
  unfold stationaryGraphPressure
  have eq (i : Ix3) :
      actualFillingNativeGraphSlope A h p (actualFillingNativeADMRead p (A.chart p p)) i=
        actualGraphVerticalPhysicalSlope (h∘(A.chart p).symm)
          (actualFillingNativeADMRead p (A.chart p p)) i :=
    (actualGraph_same_regraph_actual_slope_in_Appendix_axis (h∘(A.chart p).symm)
      (actualAxisRepack (actualFillingNativeADMRead p (A.chart p p))).2 i).symm
  simp only [eq]

private theorem c30rTod5_the_actual_joint_written_pressure_is_continuous_in_retained_parameter_and_first_jet
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (J : Set ℝ) (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target)
    (G : ∀ i j,ContinuousOn (fun s=>((F.G s p y)⁻¹) i j) J) :
    ContinuousOn (fun z : ℝ×ActualGraphFullJet=>
      actualGraphNativeFullJetPressure ((F.nativeSharp z.1).metricAt 0 p) (y,z.2.2))
      (J×ˢuniv) := by
  let Q (z : ℝ×ActualGraphFullJet) := (F.G z.1 p y)⁻¹
  let a (j : Ix3) (z : ℝ×ActualGraphFullJet) := z.2.2.2 j
  have aC (j : Ix3) : Continuous (a j) :=
    (show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) j).continuous.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have Qc (i j : Ix4) : ContinuousOn (fun z=>Q z i j) (J×ˢuniv) :=
    (G i j).comp continuous_fst.continuousOn (fun _ Z=>Z.1)
  have part (i : Ix4) : ContinuousOn (fun z=>∑ j : Ix3,Q z i j.succ*a j z) (J×ˢuniv) :=
    continuousOn_finset_sum _ (fun j _=>(Qc i j.succ).mul (aC j).continuousOn)
  have sq : ContinuousOn (fun z=>∑ i : Ix3,∑ j : Ix3,Q z i.succ j.succ*a i z*a j z)
      (J×ˢuniv) :=
    continuousOn_finset_sum _ (fun i _=>continuousOn_finset_sum _ (fun j _=>
      ((Qc i.succ j.succ).mul (aC i).continuousOn).mul (aC j).continuousOn))
  have zeroC : ContinuousOn (fun _ : ℝ×ActualGraphFullJet=>(0:ℝ)) (J×ˢ(univ:Set ActualGraphFullJet)) :=
    continuousOn_const
  have twoC : ContinuousOn (fun _ : ℝ×ActualGraphFullJet=>(2:ℝ)) (J×ˢ(univ:Set ActualGraphFullJet)) :=
    continuousOn_const
  have polynomial : ContinuousOn (fun z : ℝ×ActualGraphFullJet=>
    0-Q z 0 0+2*(∑ j : Ix3,Q z 0 j.succ*a j z)-
      (∑ i : Ix3,∑ j : Ix3,Q z i.succ j.succ*a i z*a j z)) (J×ˢuniv) :=
    ((zeroC.sub (Qc 0 0)).add (twoC.mul (part 0))).sub sq
  refine polynomial.congr ?_
  intro z _
  have read :
      (F.nativeSharp z.1).metricAt 0 p
        (actualGraphNativeFullJetEvent (y,z.2.2))=F.G z.1 p y := by
    calc
      _ = (F.nativeSharp z.1).metricAt 0 p (actualFillingNativeADMRead p y) := by
        simp only [actualGraphNativeFullJetEvent,ActualFillingNativeADMAtlas.metricAt,
          actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
      _ = _ := F.nativeSharpReadsAllOriginalMetricSlots z.1 0 p y
  let writtenInverse : Matrix Ix4 Ix4 ℝ :=
    ((F.nativeSharp z.1).metricAt 0 p (actualGraphNativeFullJetEvent (y,z.2.2)))⁻¹
  let scalar : Matrix Ix4 Ix4 ℝ→ℝ := fun q=>0-q 0 0+2*(∑ j : Ix3,q 0 j.succ*a j z)-
    (∑ i : Ix3,∑ j : Ix3,q i.succ j.succ*a i z*a j z)
  have actual : actualGraphNativeFullJetPressure ((F.nativeSharp z.1).metricAt 0 p) (y,z.2.2)=
      scalar writtenInverse := rfl
  have exactInv : writtenInverse=Q z := congrArg (fun q : Matrix Ix4 Ix4 ℝ=>q⁻¹) read
  exact actual.trans (congrArg scalar exactInv)

private theorem c30rTod5_the_written_full_jet_keeps_its_own_center
    (h : SpaceModel→ℝ) (y : SpaceModel) :
    (y,(actualGraphFullJetDisplay h y).2)=actualGraphFullJetDisplay h y := rfl

attribute [local irreducible] ActualFillingNativeADMAtlas.metricAt actualGraphFullJetDisplay
  actualGraphNativeFullJetPressure actualFillingCenteredNativePressure

private theorem c30rTod5_the_scalar_contact_gap_of_the_same_pressure_limits_is_nonnegative
    (t l p : ℕ→ℝ) (t₀ l₀ p₀ : ℝ)
    (tL : Tendsto t atTop (𝓝 t₀)) (lL : Tendsto l atTop (𝓝 l₀))
    (pL : Tendsto p atTop (𝓝 p₀)) (lpos : 0<l₀) (ppos : 0<p₀)
    (finite : ∀ n,0≤(1+t n)^4/4-(1-(t n)^2)*(l n)^((2:ℝ)/3)/p n) :
    0≤(1+t₀)^4/4-(1-t₀^2)*l₀^((2:ℝ)/3)/p₀ := by
  have rpowL : Tendsto (fun n=> (l n)^((2:ℝ)/3)) atTop (𝓝 (l₀^((2:ℝ)/3))) :=
    ((Real.contDiffAt_rpow_const_of_ne (n:=1) (p:=((2:ℝ)/3))
      lpos.ne').continuousAt.tendsto).comp lL
  have top : Tendsto (fun n=>(1+t n)^4/4) atTop (𝓝 ((1+t₀)^4/4)) :=
    (((tendsto_const_nhds (x:=(1:ℝ))).add tL).pow 4).div_const 4
  have num : Tendsto (fun n=>(1-(t n)^2)*(l n)^((2:ℝ)/3)) atTop
      (𝓝 ((1-t₀^2)*l₀^((2:ℝ)/3))) :=
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (tL.pow 2)).mul rpowL
  have den : Tendsto (fun n=>(1-(t n)^2)*(l n)^((2:ℝ)/3)/p n) atTop
      (𝓝 ((1-t₀^2)*l₀^((2:ℝ)/3)/p₀)) := num.div pL ppos.ne'
  have all : Tendsto (fun n=>(1+t n)^4/4-(1-(t n)^2)*(l n)^((2:ℝ)/3)/p n) atTop
      (𝓝 ((1+t₀)^4/4-(1-t₀^2)*l₀^((2:ℝ)/3)/p₀)) := top.sub den
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=(0:ℝ))) all
    (Eventually.of_forall finite)

/-- The ambient values and first jet of the retained local subsequence
are those of the one uniformly selected height, with its strictly positive
pressure at the original chart center. -/
private theorem c30rTod5_retained_moving_jet_and_positive_centered_pressure_are_read_from_the_same_uniform_height
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (u : ℕ→B→ᵇℝ) (w : B→ᵇℝ) (U : Tendsto u atTop (𝓝 w)) (x : B)
    (R : C30RTod5FilledSharpPhysicalLimitJetGerm A D u x (A.chart x x)) :
    let y := A.chart x x
    let v := (w:B→ℝ)∘(A.chart x).symm
    Tendsto (fun n=>actualGraphFullJetDisplay (u (R.subseq n)∘(A.chart x).symm) y)
      atTop (𝓝 (actualGraphFullJetDisplay v y)) ∧
      0<actualFillingCenteredNativePressure A D 0 x v := by
  intro y v
  have same (z : SpaceModel) (Z : z∈R.germ.W) : v z=R.germ.height z := by
    obtain ⟨i,b,I,Bb,H⟩ := R.germ.readHeight z Z
    exact c30rLead14_uniform_height_limit_reads_the_actual_moving_event u w U i I b
      ((A.chart x).symm z) Bb (R.germ.height z) H
  have samegerm : v=ᶠ[𝓝 y]R.germ.height :=
    (R.germ.openW.eventually_mem R.germ.center).mono same
  have fj : actualGraphFullJetDisplay v y=actualGraphFullJetDisplay R.germ.height y := by
    simp only [actualGraphFullJetDisplay,samegerm.eq_of_nhds,samegerm.fderiv_eq]
  have positive : 0<actualGraphNativeFullJetPressure (D.metricAt 0 x)
      (actualGraphFullJetDisplay R.germ.height y) :=
    lt_of_lt_of_eq (R.germ.strict y R.germ.center)
      (c30rLead14_the_original_stationary_jet_pressure_reads_the_same_normalized_clock
        A D 0 x R.germ.height y).symm
  constructor
  · rw [fj]
    exact R.movingJet y R.germ.center (fun _=>y) tendsto_const_nhds
  · have h := c30rTod5_centered_true_filled_pressure_is_the_retained_full_jet A D x (w:B→ℝ)
    change 0<actualFillingCenteredNativePressure A D 0 x ((w:B→ℝ)∘(A.chart x).symm)
    rw [h]
    change 0<actualGraphNativeFullJetPressure (D.metricAt 0 x) (actualGraphFullJetDisplay v y)
    rwa [fj]

/-- The actual centered lapse denominator follows the moving physical
jets and the same varying metric, before the scalar contact inequality is
formed. Each equality below changes only one selected reading. -/
private theorem c30rTod5_the_centered_pressure_follows_the_original_parameter_and_retained_native_moving_jets
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (x : B) (J : Set ℝ) (s : ℝ) (S : s∈J) (tn : ℕ→ℝ) (T : ∀ n,tn n∈J)
    (tL : Tendsto tn atTop (𝓝 s)) (u : ℕ→B→ᵇℝ) (w : B→ᵇℝ)
    (jc : ∀ i j : Ix4,ContinuousOn (fun r=>(F.G r x (A.chart x x))⁻¹ i j) J)
    (jL : Tendsto (fun n=>actualGraphFullJetDisplay (u n∘(A.chart x).symm) (A.chart x x))
      atTop (𝓝 (actualGraphFullJetDisplay ((w:B→ℝ)∘(A.chart x).symm) (A.chart x x)))) :
    Tendsto (fun n=>actualFillingCenteredNativePressure A (F.nativeSharp (tn n)) 0 x
      (u n∘(A.chart x).symm)) atTop (𝓝
      (actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x ((w:B→ℝ)∘(A.chart x).symm))) := by
  let y := A.chart x x
  have Y : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  let jn (n : ℕ) : ActualGraphFullJet := actualGraphFullJetDisplay (u n∘(A.chart x).symm) y
  let j₀ : ActualGraphFullJet := actualGraphFullJetDisplay ((w:B→ℝ)∘(A.chart x).symm) y
  let D₀ : Set (ℝ×ActualGraphFullJet) := J×ˢuniv
  let M (z : ℝ×ActualGraphFullJet) : ℝ :=
    actualGraphNativeFullJetPressure ((F.nativeSharp z.1).metricAt 0 x) (y,z.2.2)
  have pp : ContinuousWithinAt M D₀ (s,j₀) :=
    (c30rTod5_the_actual_joint_written_pressure_is_continuous_in_retained_parameter_and_first_jet
      A F J x y Y jc) (s,j₀) ⟨S,mem_univ _⟩
  have nearby : Tendsto (fun n=>(tn n,jn n)) atTop (𝓝 (s,j₀)) := tL.prodMk_nhds jL
  have inside : ∀ᶠ n in atTop,(tn n,jn n)∈D₀ := Eventually.of_forall (fun n=>⟨T n,mem_univ _⟩)
  have nj : Tendsto (fun n=>(tn n,jn n)) atTop (𝓝[D₀] (s,j₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨nearby,inside⟩
  have pressureRead (r : ℝ) (h : B→ℝ) :
      actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (h∘(A.chart x).symm)=
        M (r,actualGraphFullJetDisplay (h∘(A.chart x).symm) y) := by
    change _=actualGraphNativeFullJetPressure ((F.nativeSharp r).metricAt 0 x)
      (y,(actualGraphFullJetDisplay (h∘(A.chart x).symm) y).2)
    rw [c30rTod5_the_written_full_jet_keeps_its_own_center]
    exact c30rTod5_centered_true_filled_pressure_is_the_retained_full_jet A (F.nativeSharp r) x h
  let pSeq (n : ℕ) : ℝ :=
    actualFillingCenteredNativePressure A (F.nativeSharp (tn n)) 0 x (u n∘(A.chart x).symm)
  let pEnd : ℝ := actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x ((w:B→ℝ)∘(A.chart x).symm)
  have ps : (fun n=>M (tn n,jn n))=pSeq := funext (fun n=>(pressureRead (tn n) (u n)).symm)
  have pe : M (s,j₀)=pEnd := (pressureRead s w).symm
  have raw : Tendsto (fun n=>M (tn n,jn n)) atTop (𝓝 (M (s,j₀))) := pp.tendsto.comp nj
  rw [ps,pe] at raw
  exact raw

/-- Pointwise contact at the same compact limit is enough; we
do not need to force all local first jets onto one simultaneous
subsequence. Uniform convergence of heights identifies the
smooth local jet with the one and only physical limiting height. -/
theorem c30rTod5_the_same_filled_uniform_limit_inherits_its_nonnegative_actual_comparison
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (L : ℝ→B→ℝ) (J : Set ℝ) (s : J) (t : ℕ→J)
    (tL : Tendsto t atTop (𝓝 s))
    (u : ℕ→B→ᵇℝ) (w : B→ᵇℝ) (U : Tendsto u atTop (𝓝 w))
    (x₀ : B) (u₀ : ∀ n,u n x₀=0)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (rooms : ∀ p y,y∈(A.chart p).target→
      Nonempty (C30RTod5FilledSharpPhysicalLimitJetGerm A (F.nativeSharp s.val) u p y))
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (J×ˢ(A.chart p).target))
    (K : Set B) (Lc : ∀ x∈K,Continuous (fun z : J=>L z.val x))
    (Ls : ∀ x∈K,0<L s.val x)
    (gap : ∀ n x,x∈K→0≤c30rTod5NativeSharpContactGap F L (t n).val (u n) x) :
    C30RTod5ActualNormalizedSharpZero F x₀ s.val w ∧
      ∀ x∈K,0≤c30rTod5NativeSharpContactGap F L s.val w x := by
  have nativeRooms (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      Nonempty (C30RLead14PhysicalStationaryLimitGerm A (F.nativeSharp s.val) 0 u p y) := by
    obtain ⟨R⟩ := rooms p y Y
    exact ⟨R.germ⟩
  have S : C30RTod5ActualNormalizedSharpZero F x₀ s.val w :=
    c30rTod5_the_same_uniform_height_limit_owns_the_smooth_actual_filled_zero
      A (F.nativeSharp s.val) 0 hq u w U x₀ u₀ nativeRooms
  refine ⟨S,?_⟩
  intro x X
  let y := A.chart x x
  have Y : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  obtain ⟨R⟩ := rooms x y Y
  let j : ℕ→ℕ := R.subseq
  let uk : ℕ→B→ᵇℝ := u∘j
  let tn (n : ℕ) : ℝ := (t (j n)).val
  let v := (w:B→ℝ)∘(A.chart x).symm
  let pSeq (n : ℕ) : ℝ := actualFillingCenteredNativePressure A (F.nativeSharp (tn n)) 0 x
    (uk n∘(A.chart x).symm)
  let pEnd : ℝ := actualFillingCenteredNativePressure A (F.nativeSharp s.val) 0 x v
  obtain ⟨jet,positive⟩ :=
    c30rTod5_retained_moving_jet_and_positive_centered_pressure_are_read_from_the_same_uniform_height
      A (F.nativeSharp s.val) u w U x R
  have TT : Tendsto (fun n=>t (j n)) atTop (𝓝 s) := tL.comp R.cofinal.tendsto_atTop
  have nt : Tendsto tn atTop (𝓝 s.val) := continuous_subtype_val.continuousAt.tendsto.comp TT
  have nl : Tendsto (fun n=>L (tn n) x) atTop (𝓝 (L s.val x)) :=
    (Lc x X).continuousAt.tendsto.comp TT
  let G (z : ℝ×SpaceModel) : Matrix Ix4 Ix4 ℝ := F.G z.1 x z.2
  have joined (i j : Ix4) : ContinuousOn (fun r=>(F.G r x (A.chart x x))⁻¹ i j) J := by
    have raw : ContDiffOn ℝ ∞ (fun z=>(G z)⁻¹ i j) (J×ˢ(A.chart x).target) :=
      actualMatrix_inverse_coefficient_contDiffOn _ G (joint x)
        (fun z Z=>(F.negative z.1 x z.2 Z.2).ne) i j
    let embed : ℝ→ℝ×SpaceModel := fun r=>(r,y)
    have constantY : Continuous (fun _ : ℝ=>y) := continuous_const
    have eb : Continuous embed :=
      (continuous_id : Continuous (id : ℝ→ℝ)).prodMk constantY
    have maps : MapsTo embed J (J×ˢ(A.chart x).target) := fun r Z=>⟨Z,Y⟩
    have one : ContinuousOn ((fun z : ℝ×SpaceModel=>(G z)⁻¹ i j)∘embed) J :=
      raw.continuousOn.comp eb.continuousOn maps
    change ContinuousOn ((fun z : ℝ×SpaceModel=>(G z)⁻¹ i j)∘embed) J
    exact one
  have pp : Tendsto pSeq atTop (𝓝 pEnd) :=
    c30rTod5_the_centered_pressure_follows_the_original_parameter_and_retained_native_moving_jets
      A F x J s.val s.property tn (fun n=>(t (j n)).property) nt uk w joined jet
  have finite (n : ℕ) : 0≤(1+tn n)^4/4-(1-(tn n)^2)*(L (tn n) x)^((2:ℝ)/3)/pSeq n := by
    change 0≤c30rTod5NativeSharpContactGap F L (t (j n)).val (u (j n)) x
    exact gap (j n) x X
  change 0≤(1+s.val)^4/4-(1-s.val^2)*(L s.val x)^((2:ℝ)/3)/pEnd
  exact c30rTod5_the_scalar_contact_gap_of_the_same_pressure_limits_is_nonnegative
    tn (fun n=>L (tn n) x) pSeq s.val (L s.val x) pEnd nt nl pp (Ls x X) positive finite

#print axioms c30rTod5_the_same_uniform_height_limit_owns_the_smooth_actual_filled_zero
#print axioms c30rTod5_the_same_filled_uniform_limit_inherits_its_nonnegative_actual_comparison
end
end EMClassification.Tod4
