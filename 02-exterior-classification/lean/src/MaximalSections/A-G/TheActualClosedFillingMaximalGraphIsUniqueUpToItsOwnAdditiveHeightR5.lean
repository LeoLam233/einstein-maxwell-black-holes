import C30RTod5TheExactPhysicalPairOfFilledGraphNormalsPaysStrictFluxMonotonicityR3
import TOD4_GRAPH_CLOSED_CUT_UNIQUENESS
import integration_tod3.RestActualMassPositiveAtlas

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.RestHarmonic Tod3.StationaryTransform Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [T2Space B] [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- Uniqueness of the actual closed-filling equation, not of a
projected Banach residual or a finite dimensional approximation.
The two exact divergence equations are tested using their
actual height difference, on the original fixed reference
measure. Equality of the true normals' flux energy gives
equality of the actual spatial derivatives. A single common
orientation sign determines the connected whole filling. -/
theorem c30rTod5_two_true_maximal_heights_on_the_same_closed_filling_and_slope_orientation_differ_by_one_constant
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (D : ActualFillingNativeADMAtlas A) (s : ℝ) (u v : B→ℝ)
    (U : ContMDiff CutModel RModel ∞ u) (V : ContMDiff CutModel RModel ∞ v)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (Pu : D.pressureAdmissible s u) (Pv : D.pressureAdmissible s v)
    (Zu : actualFillingCompactADMPhysicalResidual A D s u=0)
    (Zv : actualFillingCompactADMPhysicalResidual A D s v=0)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (seed : ∃ p : B,
      let r := actualFillingNativeADMRead p (A.chart p p)
      let G := D.metricAt s p
      let a := stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u p) r
      let b := stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A v p) r
      0< -chartB G r a b) :
    ∀ x y,u y-v y=u x-v x := by
  let χ := u-v
  have χC : ContMDiff CutModel RModel ∞ χ := U.sub V
  have uC (p : B) : ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he p))).of_le (by simp)
  have vC (p : B) : ContDiffOn ℝ 2 (v∘(A.chart p).symm) (A.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (V.comp_contMDiffOn (he p))).of_le (by simp)
  let R := D.registerSameHeight s u uC Pu
  let S := D.registerSameHeight s v vC Pv
  let J₁ := R.current.cutoff he χ χC
  let J₂ := S.current.cutoff he χ χC
  let E (x : B) := J₁.samePhysicalDiv x-J₂.samePhysicalDiv x
  let P (x : B) := R.writtenFixedComparisonPressure v x (A.chart x x)
  let F (x : B) := R.writtenFixedComparisonAngle v x (A.chart x x)
  have sy (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      (D.metricAt s p (actualFillingNativeADMRead p y)).transpose=
        D.metricAt s p (actualFillingNativeADMRead p y) := by
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y Y,Matrix.mul_assoc]
  have pos (x : B) : 0<P x := by
    let y := A.chart x x
    let z := actualFillingNativeADMRead x y
    have Y := (A.chart x).map_source (A.memSource x)
    have inv : ((D.metricAt s x z)⁻¹).transpose=(D.metricAt s x z)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv,sy x y Y]
    change 0<c30rTod5WrittenComparisonPressure (D.metricAt s x z)
      (actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A v x z))
    unfold c30rTod5WrittenComparisonPressure
    rw [←actualFilling_true_pressure_same_full_conormal_quadratic _ _ _ inv]
    exact Pv x y Y
  have pair (x : B) :
      let z := actualFillingNativeADMRead x (A.chart x x)
      let G := D.metricAt s x
      F x= -chartB G z (stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u x) z)
        (stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A v x) z) := by
    intro z G
    let a := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A u x z)
    let b := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A v x z)
    let Q := stationaryGraphPressure G (actualFillingNativeGraphSlope A v x) z
    have Y := (A.chart x).map_source (A.memSource x)
    have d := (actualFilling_native_ADM_metric_same_negative_and_symmetric D s x _ Y).1
    have eig : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,sy x _ Y]
    have rq : P x=Q :=
      (actualFilling_true_pressure_same_full_conormal_quadratic G (actualFillingNativeGraphSlope A v x) z eig).symm
    have Qp : 0<Q := Pv x _ Y
    have rp : Q^(-(1/2):ℝ)=(Real.sqrt Q)⁻¹ := by
      rw [Real.rpow_neg Qp.le,Real.sqrt_eq_rpow]
    have row (i : Ix4) : stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A v x) z i=
        -(Real.sqrt Q)⁻¹ * ((G z)⁻¹ *ᵥ b) i := by
      unfold stationaryGraphNormalCoord
      change ((∑ j : Ix3,(G z)⁻¹ i j.succ*actualFillingNativeGraphSlope A v x z j)-
          (G z)⁻¹ i 0)/Real.sqrt Q=_
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,b,actualFillingTimeGraphConormal,
        Fin.cases_zero,Fin.cases_succ,mul_one,mul_neg,Finset.sum_neg_distrib,div_eq_mul_inv]
      ring
    rw [actualGraph_written_same_physical_normal_lowering G (actualFillingNativeGraphSlope A u x)
      z (sy x _ Y) (isUnit_iff_ne_zero.mpr d.ne)]
    change (-(P x)^(-(1/2):ℝ))*(a ⬝ᵥ ((G z)⁻¹ *ᵥ b))/
      Real.sqrt (stationaryGraphPressure G (actualFillingNativeGraphSlope A u x) z)=_
    rw [rq,rp]
    have sum : (∑ i : Ix4,a i*stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A v x) z i)=
        -(Real.sqrt Q)⁻¹*(a ⬝ᵥ ((G z)⁻¹ *ᵥ b)) := by
      rw [dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [row i]
      ring
    change _ = - (-(∑ i : Ix4,a i*stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A v x) z i)/
      Real.sqrt (stationaryGraphPressure G (actualFillingNativeGraphSlope A u x) z))
    rw [sum]
    ring
  have order : ∀ x,1≤F x :=
    fun x=>c30rTod5_one_actual_matching_rim_sign_orients_the_entire_true_temporal_comparison_band
      A D s u v uC vC Pu Lor univ ⟨univ_nonempty,isPreconnected_univ⟩ (fun x _=>pos x)
      (by
        obtain ⟨p,pr⟩ := seed
        have positive : 0<F p := by rw [pair p]; exact pr
        exact ⟨p,mem_univ _,positive⟩) x (mem_univ x)
  have Zu' : R.residual=0 :=
    (c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual A D R s u rfl rfl rfl).trans Zu
  have Zv' : S.residual=0 :=
    (c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual A D S s v rfl rfl rfl).trans Zv
  have readE (p x : B) (X : x∈(A.chart p).source) :
      E x=∑ i : Ix3,chartDirectional (endUnitAxis i) (χ∘(A.chart p).symm) (A.chart p x)*
        (R.current.field p (A.chart p x) i-S.current.field p (A.chart p x) i) := by
    let y := A.chart p x
    have Y := (A.chart p).map_source X
    have z₁ : R.current.writtenDiv p y=0 :=
      (R.current.same_written_div_on_overlap x p x ⟨A.memSource x,X⟩).symm.trans (congrFun Zu' x)
    have z₂ : S.current.writtenDiv p y=0 :=
      (S.current.same_written_div_on_overlap x p x ⟨A.memSource x,X⟩).symm.trans (congrFun Zv' x)
    change J₁.writtenDiv x (A.chart x x)-J₂.writtenDiv x (A.chart x x)=_
    rw [J₁.same_written_div_on_overlap x p x ⟨A.memSource x,X⟩,
      J₂.same_written_div_on_overlap x p x ⟨A.memSource x,X⟩]
    rw [R.current.cutoff_same_written_product he χ χC p y Y,
      S.current.cutoff_same_written_product he χ χC p y Y,z₁,z₂]
    simp only [mul_zero,zero_mul,zero_add,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have effects (x : B) :
      0≤E x ∧ (E x=0→actualFillingNativeGraphSlope A u x (actualFillingNativeADMRead x (A.chart x x))=
        actualFillingNativeGraphSlope A v x (actualFillingNativeADMRead x (A.chart x x))) := by
    let e := A.chart x
    let y := e x
    let r := actualFillingNativeADMRead x y
    let G := D.metricAt s x
    let a := actualFillingNativeGraphSlope A u x
    let b := actualFillingNativeGraphSlope A v x
    let ρ := actualHorizontalChartDensity (A.metric x) y
    have Y := e.map_source (A.memSource x)
    have rp : 0<ρ := Real.sqrt_pos.mpr (A.metricPositive x y Y)
    have slope (i : Ix3) : chartDirectional (endUnitAxis i) (χ∘e.symm) y=a r i-b r i := by
      have df := ((uC x).contDiffAt (e.open_target.mem_nhds Y)).differentiableAt (by norm_num)
      have dg := ((vC x).contDiffAt (e.open_target.mem_nhds Y)).differentiableAt (by norm_num)
      change fderiv ℝ ((u∘e.symm)-(v∘e.symm)) y (endUnitAxis i)=_
      rw [((df.hasFDerivAt).sub dg.hasFDerivAt).fderiv]
      change _=chartDirectional (endUnitAxis i) (u∘e.symm) (actualAxisRepack r).2-
        chartDirectional (endUnitAxis i) (v∘e.symm) (actualAxisRepack r).2
      rw [show (actualAxisRepack r).2=y from by simp only [r,actualFillingNativeADMRead,
        ContinuousLinearEquiv.apply_symm_apply]]
      rfl
    let W := ∑ i : Ix3,(a r i-b r i)*(stationaryGraphSpatialFlux G a r i-stationaryGraphSpatialFlux G b r i)
    have er : E x=W/ρ := by
      rw [readE x x (A.memSource x)]
      change (∑ i : Ix3,chartDirectional (endUnitAxis i) (χ∘e.symm) y*
        (stationaryGraphSpatialFlux G a r i/ρ-stationaryGraphSpatialFlux G b r i/ρ))=W/ρ
      rw [show W/ρ=∑ i : Ix3,((a r i-b r i)*
        (stationaryGraphSpatialFlux G a r i-stationaryGraphSpatialFlux G b r i))/ρ from
        by unfold W; rw [Finset.sum_div]]
      apply Finset.sum_congr rfl
      intro i _
      rw [slope]
      ring
    obtain ⟨J,Jg⟩ := Lor x y Y
    have Dneg := (actualFilling_native_ADM_metric_same_negative_and_symmetric D s x y Y).1
    have Sg := sy x y Y
    have Fg (v w : SpaceTimeModel) := (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator
      G r v w Sg).symm.trans (Jg v w)
    have T := order x
    rw [pair x] at T
    obtain ⟨_,positive,zero⟩ :=
      c30rTod5_two_true_future_graph_normals_pay_their_exact_nonnegative_physical_flux_difference_and_its_zero_case
        G r a b Sg Dneg J Fg (Pu x y Y) (Pv x y Y) T
    exact ⟨er.symm ▸ div_nonneg positive rp.le,fun h=>zero.mp ((div_eq_zero_iff.mp (er.symm.trans h)).resolve_right rp.ne')⟩
  have cont : Continuous E := by
    rw [continuous_iff_continuousAt]
    intro p
    let e := A.chart p
    let y := e p
    let O := e.target
    have Y := e.map_source (A.memSource p)
    have H (i : Ix3) : ContinuousAt
        (chartDirectional (endUnitAxis i) (χ∘e.symm)) y :=
      ((((contMDiffOn_iff_contDiffOn.mp (χC.comp_contMDiffOn (he p))).fderiv_of_isOpen
        e.open_target (m:=1) (by simp)).clm_apply contDiffOn_const).contDiffAt
          (e.open_target.mem_nhds Y)).continuousAt
    have C₀ (i : Ix3) : ContinuousAt (fun z=>R.current.field p z i-S.current.field p z i) y :=
      (((R.current.diff p i).sub (S.current.diff p i)).contDiffAt (e.open_target.mem_nhds Y)).continuousAt
    let g (i : Ix3) (z : SpaceModel) := chartDirectional (endUnitAxis i) (χ∘e.symm) z*
      (R.current.field p z i-S.current.field p z i)
    have sC (S : Finset Ix3) : ContinuousAt (fun z=>∑ i ∈ S,g i z) y := by
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuousAt_const
      | insert i S notMem ih =>
        have Hi : ContinuousAt (g i) y := (H i).mul (C₀ i)
        have T : (fun z=>∑ j ∈ insert i S,g j z)=g i+(fun z=>∑ j ∈ S,g j z) := by
          funext z
          exact Finset.sum_insert notMem
        rw [T]
        exact Hi.add ih
    have C₁ : ContinuousAt (fun z=>∑ i : Ix3,chartDirectional (endUnitAxis i) (χ∘e.symm) z*
        (R.current.field p z i-S.current.field p z i)) y := sC Finset.univ
    have near : ∀ᶠ x in 𝓝 p,x∈e.source := e.open_source.mem_nhds (A.memSource p)
    exact ((C₁.comp (e.continuousAt (A.memSource p))).congr_of_eventuallyEq
      (near.mono (fun x X=>readE p x X)))
  obtain ⟨I₁,Z₁⟩ := actualFilling_physical_C1_current_same_fixed_mean_zero A J₁ he
  obtain ⟨I₂,Z₂⟩ := actualFilling_physical_C1_current_same_fixed_mean_zero A J₂ he
  have IE : Integrable E A.volume := I₁.sub I₂
  have I0 : (∫ x,E x ∂A.volume)=0 := by unfold E; rw [integral_sub I₁ I₂,Z₁,Z₂,sub_self]
  have ae : E=ᵐ[A.volume]0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all A.volume (fun x=>(effects x).1)) IE).mp I0
  letI : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
  have all (x : B) : E x=0 := by
    by_contra n
    let W := ({x : B|E x=0})ᶜ
    have op : IsOpen W := (isClosed_eq cont continuous_const).isOpen_compl
    have μ : A.volume W=0 := ae_iff.mp ae
    exact (op.measure_pos _ ⟨x,n⟩).ne' μ
  have du (p : B) :
      fderiv ℝ (u∘(A.chart p).symm) (A.chart p p)=
        fderiv ℝ (v∘(A.chart p).symm) (A.chart p p) := by
    let f := fderiv ℝ (u∘(A.chart p).symm) (A.chart p p)
    let g := fderiv ℝ (v∘(A.chart p).symm) (A.chart p p)
    have axis (i : Ix3) : f (endUnitAxis i)=g (endUnitAxis i) := by
      have H := congrFun ((effects p).2 (all p)) i
      simpa only [actualFillingNativeGraphSlope,actualFillingNativeADMRead,
        ContinuousLinearEquiv.apply_symm_apply,chartDirectional,f,g] using H
    apply ContinuousLinearMap.ext
    intro w
    change f w=g w
    rw [←sum_smul_endUnitAxis w,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,axis]
  have same (p : B) : mfderiv CutModel RModel u p=mfderiv CutModel RModel v p := by
    have equ := du p
    have P := hq p
    -- Transfer the common coordinate differential back through the SAME
    -- actual chart, rather than compare these physical tangent maps by
    -- an arbitrary identification of their components.
    have pc := (P.contMDiffAt ((A.chart p).open_source.mem_nhds (A.memSource p))).mdifferentiableAt (by simp)
    have near : ∀ᶠ z in 𝓝 p,z∈(A.chart p).source :=
      (A.chart p).open_source.mem_nhds (A.memSource p)
    have ue : (u∘(A.chart p).symm)∘(A.chart p)=ᶠ[𝓝 p] u :=
      near.mono (fun z Z=>congrArg u ((A.chart p).left_inv Z))
    have ve : (v∘(A.chart p).symm)∘(A.chart p)=ᶠ[𝓝 p] v :=
      near.mono (fun z Z=>congrArg v ((A.chart p).left_inv Z))
    have Y := (A.chart p).map_source (A.memSource p)
    apply ContinuousLinearMap.ext
    intro z
    change (show ℝ from mfderiv CutModel RModel u p z)=
      (show ℝ from mfderiv CutModel RModel v p z)
    let e := A.chart p
    let J := mfderiv CutModel (𝓘(ℝ,SpaceModel)) e p
    have physical (w : B→ℝ)
        (W : ContDiffOn ℝ 2 (w∘e.symm) e.target)
        (E : (w∘e.symm)∘e=ᶠ[𝓝 p] w) :
        fderiv ℝ (w∘e.symm) (e p) (J z)=(show ℝ from mfderiv CutModel RModel w p z) := by
      have d : MDifferentiableAt (𝓘(ℝ,SpaceModel)) RModel (w∘e.symm) (e p) :=
        (W.contDiffAt (e.open_target.mem_nhds Y)).contMDiffAt.mdifferentiableAt (by norm_num)
      have C := mfderiv_comp_apply p d pc z
      have C' : (mfderiv (𝓘(ℝ,SpaceModel)) RModel (w∘e.symm) (e p)) (J z)=
        (show ℝ from mfderiv CutModel RModel w p z) :=
        C.symm.trans (DFunLike.congr_fun (E.mfderiv_eq (I:=CutModel) (I':=RModel)) z)
      have C'' : (show ℝ from (mfderiv (𝓘(ℝ,SpaceModel)) RModel (w∘e.symm) (e p)) (J z))=
        (show ℝ from mfderiv CutModel RModel w p z) :=
        congrArg (fun r : TangentSpace RModel (w (e.symm (e p))) => (show ℝ from r)) C'
      rw [mfderiv_eq_fderiv] at C''
      exact C''
    rw [←physical u (uC p) ue,←physical v (vC p) ve,equ]
  intro x
  exact filledCutHeight_difference_constant (fun p=>mfderiv CutModel RModel u p) u v
    (fun p=>(U.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt)
    (fun p=>same p ▸ (V.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt) x

#print axioms c30rTod5_two_true_maximal_heights_on_the_same_closed_filling_and_slope_orientation_differ_by_one_constant
end
end EMClassification.Tod4
