import integration_tod3.StationaryActualRankConnectionGerm
import integration_tod3.StationaryActualKillingMetric
import integration_tod3.StationaryConformalNabla
import integration_tod3.StationaryActualMixedMaxwell

/-! The exterior and symmetric jets of the same normalized
stationary angular generator ζ. In T=∂t coordinates the scalar
normalization is ζ₀=−σ, so the true mixed connection trace
and the Maxwell contraction are obtained by differentiation. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Tod4
open scoped Topology BigOperators
noncomputable section

def writtenZetaGrad (g : Cov2) (ζ : SpaceTimeModel→Cov) (x : SpaceTimeModel) : Cov₂ :=
  covDOne (writtenGamma g x) (ζ x) (chartOnePartial ζ x)

def writtenZetaExterior (ζ : SpaceTimeModel→Cov) : Cov2 :=
  fun x i j=>chartOnePartial ζ x i j-chartOnePartial ζ x j i

def writtenZetaSymmetricGrad (g : Cov2) (ζ : SpaceTimeModel→Cov) (x : SpaceTimeModel) : Cov₂ :=
  halfsym (writtenZetaGrad g ζ x)

theorem actual_writtenZetaExterior_skew (ζ : SpaceTimeModel→Cov) (x : SpaceTimeModel) :
    (writtenZetaExterior ζ x).transpose= -writtenZetaExterior ζ x := by
  ext i j
  change chartOnePartial ζ x j i-chartOnePartial ζ x i j=
    -(chartOnePartial ζ x i j-chartOnePartial ζ x j i)
  ring

theorem actual_writtenZetaExterior_is_covariant (g : Cov2) (ζ : SpaceTimeModel→Cov)
    (x : SpaceTimeModel) (H : MetricConnectionAt g x) (i j : I) :
    writtenZetaExterior ζ x i j=exd (writtenZetaGrad g ζ x) i j := by
  unfold writtenZetaExterior exd writtenZetaGrad covDOne
  have eq : (∑ k,writtenGamma g x k j i*ζ x k)=(∑ k,writtenGamma g x k i j*ζ x k) :=
    Finset.sum_congr rfl (fun k _=>congrArg (fun v=>v*ζ x k) (actual_writtenGamma_torsion g x H k j i))
  rw [eq]
  ring

theorem actual_normalized_stationary_zeta_contract
    (ζ : SpaceTimeModel→Cov) (σ : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (stat : ∀ i,chartOnePartial ζ x 0 i=0)
    (normal : (fun u=>ζ u 0)=ᶠ[𝓝 x] (fun u=> -σ u)) (i : I) :
    writtenZetaExterior ζ x 0 i=chartPartial σ x i := by
  have E : chartOnePartial ζ x i 0= -(chartPartial σ x i) := by
    unfold chartOnePartial chartPartial
    rw [normal.fderiv_eq]
    change (fderiv ℝ (-σ) x) (eAxis i)=_
    rw [fderiv_neg]
    rfl
  simp only [writtenZetaExterior,stat,E,sub_neg_eq_add,zero_add]

theorem actual_writtenZetaSymmetricGrad_invariant
    (g : Cov2) (ζ : SpaceTimeModel→Cov) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (hG : ∀ i j,translationInvariantOn (eAxis 0) (fun u=>g u i j) U)
    (hZ : ∀ i,translationInvariantOn (eAxis 0) (fun u=>ζ u i) U)
    (dg : ∀ i j,DifferentiableOn ℝ (fun u=>g u i j) U)
    (dζ : ∀ i,DifferentiableOn ℝ (fun u=>ζ u i) U) (i j : I) :
    translationInvariantOn (eAxis 0) (fun u=>writtenZetaSymmetricGrad g ζ u i j) U := by
  intro t x hx ht
  have G (a b c : I) : writtenGamma g (x+t • eAxis 0) a b c=writtenGamma g x a b c :=
    actual_stationary_christoffel_invariant g U hU hG dg a b c t x hx ht
  have Z (a : I) : ζ (x+t • eAxis 0) a=ζ x a := hZ a t x hx ht
  have P (d a : I) : chartOnePartial ζ (x+t • eAxis 0) d a=chartOnePartial ζ x d a :=
    congrArg (fun M : SpaceTimeModel→L[ℝ] ℝ=>M (eAxis d))
      (actual_translationInvariant_fderiv (eAxis 0) (fun u=>ζ u a) U hU (hZ a) (dζ a) t x hx ht)
  simp only [writtenZetaSymmetricGrad,halfsym,writtenZetaGrad,covDOne,G,Z,P]

theorem actual_ZetaGrad_mixed_trace
    (g : Cov2) (ζ : SpaceTimeModel→Cov) (σ : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (H : MetricConnectionAt g x)
    (hInv : IsUnit (g x).det)
    (hK : ∀ a b,writtenStationaryGradY g x a b= -writtenStationaryGradY g x b a)
    (normal : (fun u=>ζ u 0)=ᶠ[𝓝 x] (fun u=> -σ u)) (c : I) :
    connectionTrace (mixedConnection (fun a b=>((g x)⁻¹) a b)
      (writtenStationaryY g x) (ζ x) (writtenStationaryGradY g x) (writtenZetaGrad g ζ x)) c =
      -(chartPartial σ x c) := by
  let q : Matrix I I ℝ := (g x)⁻¹
  let G : Cov₂ := fun i j=>q i j
  have hSymM : (g x).transpose=g x := by
    ext i j
    exact actual_writtenMetric_symm g x H j i
  have Gs (i j : I) : G i j=G j i := by
    have hw : q.transpose=q := by unfold q; rw [Matrix.transpose_nonsing_inv,hSymM]
    exact congrArg (fun R : Matrix I I ℝ=>R j i) hw
  change (∑ i,mixedConnection G (writtenStationaryY g x) (ζ x)
    (writtenStationaryGradY g x) (writtenZetaGrad g ζ x) i i c)=_
  rw [actual_mixed_connection_trace G _ _ _ _ c Gs hK]
  have RA (i : I) : raise G (writtenStationaryY g x) i=stationTime i :=
    actual_stationaryLowerTime_raises g x H hInv i
  have RB (i : I) : raise G (writtenStationaryGradY g x c) i=writtenGamma g x i c 0 :=
    (actual_writtenStationaryGradT_raises g x H hInv i c).symm
  simp only [RA,RB,Finset.sum_add_distrib,stationTime,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,writtenZetaGrad,covDOne,sub_add_cancel]
  unfold chartOnePartial chartPartial
  rw [normal.fderiv_eq]
  change (fderiv ℝ (-σ) x) (eAxis c)=_
  rw [fderiv_neg]
  rfl

#print axioms actual_writtenZetaExterior_is_covariant
#print axioms actual_normalized_stationary_zeta_contract
#print axioms actual_writtenZetaSymmetricGrad_invariant
#print axioms actual_ZetaGrad_mixed_trace
end
end EMClassification.Tod3.StationaryRicci

