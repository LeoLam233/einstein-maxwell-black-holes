import integration_tod3.StationaryConnectionFamily
import integration_tod3.StationaryRankConnectionResponse
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! That the varied connection really has the manuscript rank/conformal
split follows from the actual spatial derivative of one metric family.
The rank relation is a chart germ so the product jets are not extra data. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter
open scoped Topology BigOperators
noncomputable section

def chartOnePartial (ω : SpaceTimeModel→Cov) (x : SpaceTimeModel) (d a : I) : ℝ :=
  chartPartial (fun u=>ω u a) x d

def writtenRankMetric (g : Cov2) (σ : SpaceTimeModel→ℝ)
    (y ζ : SpaceTimeModel→Cov) (x : SpaceTimeModel) : Cov₂ :=
  fun i j=>σ x*g x i j+y x i*ζ x j+ζ x i*y x j

theorem actual_written_partial_add (f k : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (d : I)
    (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x) :
    chartPartial (fun z=>f z+k z) x d=chartPartial f x d+chartPartial k x d := by
  change (fderiv ℝ (f+k) x) (eAxis d)=_
  rw [(hf.hasFDerivAt.add hk.hasFDerivAt).fderiv]
  rfl

theorem actual_written_partial_mul (f k : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (d : I)
    (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x) :
    chartPartial (fun z=>f z*k z) x d=
      chartPartial f x d*k x+f x*chartPartial k x d := by
  change (fderiv ℝ (f*k) x) (eAxis d)=_
  rw [(hf.hasFDerivAt.mul hk.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,chartPartial]
  ring

theorem actual_covDTwo_add (Γ : Conn) (U V : Cov₂) (dU dV : I→Cov₂) (d i j : I) :
    covDTwo Γ (fun a b=>U a b+V a b) (fun k a b=>dU k a b+dV k a b) d i j =
      covDTwo Γ U dU d i j+covDTwo Γ V dV d i j := by
  unfold covDTwo
  simp only [mul_add,Finset.sum_add_distrib]
  ring

theorem actual_written_rank_field_covariant_jet
    (g : Cov2) (σ : SpaceTimeModel→ℝ) (y ζ : SpaceTimeModel→Cov)
    (x : SpaceTimeModel) (Γ : Conn)
    (hg : ∀ i j,DifferentiableAt ℝ (fun z=>g z i j) x)
    (hσ : DifferentiableAt ℝ σ x)
    (hy : ∀ i,DifferentiableAt ℝ (fun z=>y z i) x)
    (hζ : ∀ i,DifferentiableAt ℝ (fun z=>ζ z i) x)
    (comp : ∀ d i j,covDTwo Γ (fun a b=>g x a b)
      (fun k a b=>chartPartial (fun z=>g z a b) x k) d i j=0) (d i j : I) :
    covDTwo Γ (writtenRankMetric g σ y ζ x)
      (fun k a b=>chartPartial (fun u=>writtenRankMetric g σ y ζ u a b) x k) d i j =
    covariantRankMetricJet (fun a b=>g x a b)
      (covDOne Γ (y x) (chartOnePartial y x))
      (covDOne Γ (ζ x) (chartOnePartial ζ x)) (y x) (ζ x) (fun k=>chartPartial σ x k) d i j := by
  let G : Cov₂ := fun a b=>g x a b
  let dG : I→Cov₂ := fun k a b=>chartPartial (fun z=>g z a b) x k
  let dσ : Cov := fun k=>chartPartial σ x k
  let Y := chartOnePartial y x
  let Z := chartOnePartial ζ x
  have H (k a b : I) :
      chartPartial (fun u=>writtenRankMetric g σ y ζ u a b) x k =
        conformalPerturbationJet (σ x) dσ G dG k a b+
          covectorProductJet (y x) (ζ x) Y Z k a b+covectorProductJet (ζ x) (y x) Z Y k a b := by
    unfold writtenRankMetric
    have h0 := actual_written_partial_add (fun z=>σ z*g z a b+y z a*ζ z b)
      (fun z=>ζ z a*y z b) x k ((hσ.mul (hg a b)).add ((hy a).mul (hζ b))) ((hζ a).mul (hy b))
    have h1 := actual_written_partial_add (fun z=>σ z*g z a b) (fun z=>y z a*ζ z b) x k
      (hσ.mul (hg a b)) ((hy a).mul (hζ b))
    have h2 := actual_written_partial_mul σ (fun z=>g z a b) x k hσ (hg a b)
    have h3 := actual_written_partial_mul (fun z=>y z a) (fun z=>ζ z b) x k (hy a) (hζ b)
    have h4 := actual_written_partial_mul (fun z=>ζ z a) (fun z=>y z b) x k (hζ a) (hy b)
    rw [h0,h1,h2,h3,h4]
    rfl
  simp only [H]
  change covDTwo Γ
    (fun a b=>conformalPerturbation (σ x) G a b+covectorProduct (y x) (ζ x) a b+covectorProduct (ζ x) (y x) a b)
    (fun k a b=>conformalPerturbationJet (σ x) dσ G dG k a b+
      covectorProductJet (y x) (ζ x) Y Z k a b+covectorProductJet (ζ x) (y x) Z Y k a b) d i j = _
  rw [actual_covDTwo_add,actual_covDTwo_add,
    actual_covD_conformal_product Γ (σ x) dσ G dG comp,
    actual_covD_covector_product,actual_covD_covector_product]
  unfold covariantRankMetricJet mixedMetricJet
  ring

theorem actual_angle_connection_rank_split
    (g : ℝ→Cov2) (θ : ℝ) (x : SpaceTimeModel) (σ : SpaceTimeModel→ℝ)
    (y ζ : SpaceTimeModel→Cov) (a b c : I)
    (hg : ∀ i j,DifferentiableAt ℝ (fun u=>g θ u i j) x)
    (hσ : DifferentiableAt ℝ σ x)
    (hy : ∀ i,DifferentiableAt ℝ (fun u=>y u i) x)
    (hζ : ∀ i,DifferentiableAt ℝ (fun u=>ζ u i) x)
    (read : ∀ᶠ u in 𝓝 x,∀ i j,metricAnglePerturbation g θ u i j=writtenRankMetric (g θ) σ y ζ u i j)
    (comp : ∀ d i j,covDTwo (fun a b c=>christoffel (g θ) x a b c) (fun a b=>g θ x a b)
      (fun k a b=>chartPartial (fun u=>g θ u a b) x k) d i j=0)
    (hk : ∀ i j, covDOne (fun a b c=>christoffel (g θ) x a b c) (y x) (chartOnePartial y x) i j=
          -covDOne (fun a b c=>christoffel (g θ) x a b c) (y x) (chartOnePartial y x) j i) :
    let G := fun i j=>((g θ x)⁻¹) i j
    let Γ := fun a b c=>christoffel (g θ) x a b c
    let Y := covDOne Γ (y x) (chartOnePartial y x)
    let Z := covDOne Γ (ζ x) (chartOnePartial ζ x)
    covariantProductionConnectionAngle g θ x a b c =
      mixedConnection G (y x) (ζ x) Y Z a b c+
        conformalConnectionSlot G (fun i j=>g θ x i j) (fun d=>chartPartial σ x d) a b c := by
  have H (d i j : I) :
      chartPartial (fun u=>metricAnglePerturbation g θ u i j) x d=
        chartPartial (fun u=>writtenRankMetric (g θ) σ y ζ u i j) x d := by
    unfold chartPartial
    have eq : (fun u=>metricAnglePerturbation g θ u i j)=ᶠ[𝓝 x]
        (fun u=>writtenRankMetric (g θ) σ y ζ u i j) := read.mono (fun _ h=>h i j)
    rw [eq.fderiv_eq]
  unfold covariantProductionConnectionAngle covariantLeviCivitaJet
  simp only [read.self_of_nhds,H]
  change (∑ i,((g θ x)⁻¹) a i*_) = _
  change (∑ i,((g θ x)⁻¹) a i*lowerLinearLeviCivita
    (covDTwo (fun a b c=>christoffel (g θ) x a b c) (writtenRankMetric (g θ) σ y ζ x)
      (fun k a b=>chartPartial (fun u=>writtenRankMetric (g θ) σ y ζ u a b) x k)) i b c)=_
  simp only [lowerLinearLeviCivita,
    actual_written_rank_field_covariant_jet (g θ) σ y ζ x _ hg hσ hy hζ comp]
  exact actual_rank_connection_from_covariant_jets _ _ _ _ _ _ _ hk a b c

#print axioms actual_written_rank_field_covariant_jet
#print axioms actual_angle_connection_rank_split
end
end EMClassification.Tod3.StationaryRicci

