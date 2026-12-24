import integration_tod3.StationaryActualConnectionShapeJets
import integration_tod3.StationaryActualSigmaLaplacian

/-! Trace and divergence of C in the same stationary physical
metric and ζ. This is the source-facing part of C30R L3105–3124. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Tod4
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actual_written_stationaryC_divergence
    (g : Cov2) (ζ : SpaceTimeModel→Cov) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (x : SpaceTimeModel) (hx : x∈U) (b c : I)
    (H : MetricConnectionAt g x)
    (statG : ∀ i j,translationInvariantOn (eAxis 0) (fun u=>g u i j) U)
    (statZ : ∀ i,translationInvariantOn (eAxis 0) (fun u=>ζ u i) U)
    (hgU : ∀ i j,DifferentiableOn ℝ (fun u=>g u i j) U)
    (hzU : ∀ i,DifferentiableOn ℝ (fun u=>ζ u i) U)
    (hΓU : ∀ i j k,DifferentiableOn ℝ (fun u=>christoffel g u i j k) U)
    (hS : ∀ i j,DifferentiableOn ℝ (fun u=>writtenZetaSymmetricGrad g ζ u i j) U)
    (hg : MetricJetAt g x) (hB : MetricJetAt (writtenZetaExterior ζ) x)
    (hq : MetricJetAt (fun u=>(g u)⁻¹) x) (hInv : ∀ᶠ u in 𝓝 x,IsUnit (g u).det)
    (hNeg : ∀ᶠ u in 𝓝 x,(g u).det<0)
    (hMaxwell : ∀ i j k,exteriorDerivative (hodgeTwo g (writtenZetaExterior ζ)) x i j k=0) :
    let G : Cov₂ := fun i j=>((g x)⁻¹) i j
    let Y := writtenStationaryGradY g x
    let B := writtenMatrix (writtenZetaExterior ζ) x
    let C := stationaryCField g ζ
    let RT : Cov := fun b=>ricci g x b 0
    (∑ i,covDConnection (writtenGamma g x) (C x) (chartConnJet C x) i i b c) =
      rankOneRicciSlot RT (ζ x) b c-
      (innerMixed G (fun i j=>2*Y i j) B b c+innerMixed G (fun i j=>2*Y i j) B c b)/2 := by
  let q : Matrix I I ℝ := (g x)⁻¹
  let G : Cov₂ := fun i j=>q i j
  let Γ := writtenGamma g x
  let Y := writtenStationaryGradY g x
  let Z := writtenZetaGrad g ζ x
  let B := writtenZetaExterior ζ
  let bM : Cov₂ := writtenMatrix B x
  let R : Cov := fun b=>ricci g x b 0
  let dS := chartPairJet (writtenZetaSymmetricGrad g ζ) x
  let DS := covDTwo Γ (halfsym Z) dS
  have hSymM : (g x).transpose=g x := by
    ext i j
    exact actual_writtenMetric_symm g x H j i
  have hG (i j : I) : G i j=G j i := by
    have he : q.transpose=q := by unfold q; rw [Matrix.transpose_nonsing_inv,hSymM]
    exact congrArg (fun M : Matrix I I ℝ=>M j i) he
  have liftY (i b : I) : writtenStationaryGradT g x i b=raise G (Y b) i :=
    actual_writtenStationaryGradT_raises g x H hInv.self_of_nhds i b
  have hK := (actual_stationaryMetric_chart_receipt g U hU x hx H statG hgU hΓU b).1
  have hRicT (j : I) := (actual_stationaryMetric_chart_receipt g U hU x hx H statG hgU hΓU j).2
  have hDT : (∑ i,covDContravector Γ stationTime (fun _ _=>0) i i)=0 := by
    have he (i : I) : covDContravector Γ stationTime (fun _ _=>0) i i=writtenStationaryGradT g x i i := by
      simp [covDContravector,stationTime,mul_ite,writtenStationaryGradT,stationaryGradTime,Γ]
    simp only [he,liftY]
    exact symmetric_skew_trace_zero G Y hG hK
  have hm (i j : I) : bM i j=exd Z i j := actual_writtenZetaExterior_is_covariant g ζ x H i j
  have liftB (i j : I) : actualMixedForm g B x i j=raise G (exd Z j) i := by
    change (∑ k,G i k*bM j k)=∑ k,G i k*exd Z j k
    simp only [hm]
  have hMB (i j : I) : DifferentiableAt ℝ (fun u=>actualMixedForm g B u i j) x :=
    actualChartMatrixJet_mul (fun u=>(g u)⁻¹) (fun u=>(B u).transpose) x hq (fun i j=>hB j i) i j
  have noCurrent (j : I) := actual_mixed_current_from_Maxwell g B x H hg hB hq hInv
    (Filter.Eventually.of_forall (actual_writtenZetaExterior_skew ζ)) hNeg hMaxwell j
  have hS0 : dS 0 b c=0 :=
    actual_translationInvariant_direction_zero _ _ U hU
      (actual_writtenZetaSymmetricGrad_invariant g ζ U hU statG statZ hgU hzU b c) (hS b c) x hx
  have hkin :
    (∑ i,stationTime i*DS i b c)=
       -(∑ i,(raise G (Y b) i*halfsym Z i c+raise G (Y c) i*halfsym Z i b)) :=
    by
      have eq (i : I) : halfsym Z b i=halfsym Z i b := by unfold halfsym; ring
      simpa only [eq] using actual_stationary_invariant_S_cancel Γ stationTime (halfsym Z) G Y dS b c rfl hS0
        (actual_writtenGamma_torsion g x H) liftY
  have hDζ (i : I) := (hzU i x hx).differentiableAt (hU.mem_nhds hx)
  have hDS (i j : I) := (hS i j x hx).differentiableAt (hU.mem_nhds hx)
  have hDG (i j : I) : DifferentiableAt ℝ (fun u=>writtenStationaryGradT g u i j) x :=
    (hΓU i j 0 x hx).differentiableAt (hU.mem_nhds hx)
  have jet : chartConnJet (stationaryCField g ζ) x=
      mixedShapeJet (vectorTensorJet stationTime (fun _ _=>0) (halfsym Z) dS)
      (endomorphismOneJet (writtenStationaryGradT g x) (chartPairJet (writtenStationaryGradT g) x)
        (ζ x) (chartOnePartial ζ x))
      (endomorphismOneJet (fun i j=>actualMixedForm g B x i j)
        (chartPairJet (fun y i j=>actualMixedForm g B y i j) x)
        (writtenStationaryY g x) (chartOnePartial (writtenStationaryY g) x)) := by
    funext d a i j
    exact actual_written_stationaryC_connection_jet g ζ x d a i j (fun i=>hg 0 i) hDζ hDS hDG hMB
  have htotal := actual_rank_mixed_divergence_Killing_Maxwell Γ stationTime (ζ x)
    (writtenStationaryY g x) R (fun _ _=>0) (chartOnePartial ζ x)
    (chartOnePartial (writtenStationaryY g) x) (halfsym Z) Y Z G dS
    (writtenStationaryGradT g x) (fun i j=>actualMixedForm g B x i j)
    (chartPairJet (writtenStationaryGradT g) x)
    (chartPairJet (fun y i j=>actualMixedForm g B y i j) x) b c hDT hRicT noCurrent
    (fun _ _=>rfl) (fun _ _=>rfl) liftY liftB
  have hp : (∑ i,covDConnection Γ (stationaryCField g ζ x) (chartConnJet (stationaryCField g ζ) x) i i b c)=
      rankOneRicciSlot R (ζ x) b c+divergenceTerms G Y Z stationTime DS b c := by
    rw [jet]
    exact htotal
  have hk := actual_divergence_cancels_S G Y Z stationTime (ζ x) R DS b c hG hK hkin
  have eqB : bM=exd Z := by funext i j; exact hm i j
  change (∑ i,covDConnection Γ (stationaryCField g ζ x) (chartConnJet (stationaryCField g ζ) x) i i b c)=
    rankOneRicciSlot R (ζ x) b c-(innerMixed G (fun i j=>2*Y i j) bM b c+
      innerMixed G (fun i j=>2*Y i j) bM c b)/2
  rw [hp,eqB]
  linear_combination hk

theorem actual_written_stationaryE_divergence
    (g : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (b c : I)
    (H : MetricConnectionAt g x) (hg : MetricJetAt g x)
    (hq : MetricJetAt (fun u=>(g u)⁻¹) x)
    (hInv : ∀ᶠ u in 𝓝 x,IsUnit (g u).det)
    (hσ : ContDiffAt ℝ 2 σ x) :
    let G : Cov₂ := fun i j=>((g x)⁻¹) i j
    let M := covDOne (writtenGamma g x) (scalarOne σ x) (chartOnePartial (scalarOne σ) x)
    (∑ i,covDConnection (writtenGamma g x) (stationaryEField g σ x)
      (chartConnJet (stationaryEField g σ) x) i i b c)=
      M b c-(∑ i,raise G (M i) i)/2*g x b c := by
  let Q : Cov2 := fun u=>(g u)⁻¹
  let G : Cov₂ := fun i j=>Q x i j
  let Γ := writtenGamma g x
  let v := scalarOne σ x
  let u := scalarGradRaised g σ x
  let dv := chartOnePartial (scalarOne σ) x
  let du := chartOnePartial (scalarGradRaised g σ) x
  let M := covDOne Γ v dv
  have hU (i : I) : DifferentiableAt ℝ (fun u=>scalarGradRaised g σ u i) x := by
    change DifferentiableAt ℝ (fun u=>∑ j,Q u i j*scalarOne σ u j) x
    exact DifferentiableAt.fun_sum (fun j (_ : j∈Finset.univ)=>
      (hq i j).mul (actual_partial_scalarOne σ x hσ 0 j).differentiableAt)
  have read (d a : I) := actual_raise_scalar_gradient_derivative g σ x hσ H hg hq hInv d a
  have hN (d a : I) :
      covDConnection Γ (stationaryEField g σ x) (chartConnJet (stationaryEField g σ) x) d a b c=
        conformalDeltaSlot G (writtenMatrix g x) (M d) a b c := by
    have jet : chartConnJet (stationaryEField g σ) x =
        (fun d a i j=>(connectionIdentity a i*dv d j+connectionIdentity a j*dv d i-
          (du d a*g x i j+u a*writtenPartialMatrix g x d i j))/2) := by
      funext d a i j
      exact actual_written_stationaryE_connection_jet g σ x d a i j hg hσ hU
    rw [jet]
    exact actual_conformal_covariant_jet Γ (writtenMatrix g x) (writtenPartialMatrix g x) v u dv du
      d a b c (actual_writtenCovDMetric_zero g x H) G read
  change (∑ i,covDConnection Γ (stationaryEField g σ x) (chartConnJet (stationaryEField g σ) x) i i b c)=
    M b c-(∑ i,raise G (M i) i)/2*g x b c
  rw [Finset.sum_congr rfl (fun i _=>hN i i),actual_conformal_divergence]
  have hs : M c b=M b c := actual_scalar_covHessian_symmetric g σ x hσ H c b
  rw [hs]
  unfold writtenMatrix
  ring

#print axioms actual_written_stationaryC_divergence
#print axioms actual_written_stationaryE_divergence
end
end EMClassification.Tod3.StationaryRicci

