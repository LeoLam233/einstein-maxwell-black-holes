import TOD6_HORIZON_WRITTEN_DUAL_VECTOR
import TOD6_HORIZON_LOG_WEAK_ROUGH_WITH_SOURCE_R2

open Set Filter Function MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace
namespace EMClassification
noncomputable section

def horizonWrittenBasis (i : Fin 3) : SpaceModel := (EuclideanSpace.basisFun (Fin 3) ℝ) i

def horizonWrittenAD (A : Fin 3 → Fin 3 → ℝ) (Dz : SpaceModel →L[ℝ] ℝ) : SpaceModel :=
  WithLp.toLp 2 (fun i => ∑ j, A i j*Dz (horizonWrittenBasis j))

def horizonWrittenJ (b : Fin 3 → ℝ) (v τ : ℝ) : SpaceModel :=
  WithLp.toLp 2 (fun i => -(b i*v)/(v+τ))

theorem horizon_moser_actual_log_flux_coordinate
    (A : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ)
    (v : SpaceModel → ℝ) {x : SpaceModel} (hv : DifferentiableAt ℝ v x)
    {τ m : ℝ} (hV : 0 < v x+τ) (hm : 0 < m+τ) :
    let z := fun y => Real.log ((m+τ)/(v y+τ))
    let AD := horizonWrittenAD A (fderiv ℝ z x)
    let J := horizonWrittenJ b (v x) τ
    ∀ i, (AD+J) i =
      -((∑ j, A i j*fderiv ℝ v x (horizonWrittenBasis j))+b i*v x)/(v x+τ) := by
  dsimp only
  intro i
  change (∑ j, A i j*fderiv ℝ (fun y => Real.log ((m+τ)/(v y+τ))) x (horizonWrittenBasis j))+
    -(b i*v x)/(v x+τ) = _
  simp only [horizon_log_gradient hv hV hm]
  have hSum : (∑ j, A i j*(-fderiv ℝ v x (horizonWrittenBasis j)/(v x+τ))) =
      -(∑ j, A i j*fderiv ℝ v x (horizonWrittenBasis j))/(v x+τ) := by
    calc
      _ = ∑ j, -(A i j*fderiv ℝ v x (horizonWrittenBasis j))/(v x+τ) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [← Finset.sum_div,Finset.sum_neg_distrib]
  rw [hSum]
  ring

theorem horizon_moser_actual_log_divergence_vector_test
    (A : SpaceModel → Fin 3 → Fin 3 → ℝ) (b c : SpaceModel → Fin 3 → ℝ)
    (d : SpaceModel → ℝ) (K : Set SpaceModel) (v ψ : SpaceModel → ℝ)
    {Cv Cψ Mψ : NNReal} (hv : LipschitzWith Cv v) (hψ : LipschitzWith Cψ ψ)
    (hV : ∀ x, 0 ≤ v x) (hψPos : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, |ψ x| ≤ Mψ)
    (hψS : tsupport ψ ⊆ K) (τ : NNReal) (hτ : 0 < τ) (m : ℝ) (hm : 0 < m) :
    let D := fun (u : SpaceModel → ℝ) x i => fderiv ℝ u x (horizonWrittenBasis i)
    let a := fun x (i : Fin 3) => ∑ j, A x i j*D v x j
    let z := fun y => Real.log ((m+(τ:ℝ))/(v y+τ))
    let F := fun x => horizonWrittenAD (A x) (fderiv ℝ z x)+horizonWrittenJ (b x) (v x) τ
    (∀ (f : SpaceModel → ℝ) (C : NNReal), LipschitzWith C f →
      (∀ x, 0 ≤ f x) → tsupport f ⊆ K →
      0 ≤ ∫ x, (∑ i, (a x i+b x i*v x)*D f x i)+((∑ i, c x i*D v x i)+d x*v x)*f x) →
    0 ≤ ∫ x, -inner ℝ (F x) (horizonWrittenDualVector (fderiv ℝ ψ x)) -
      ψ x*((∑ i, ((F x) i+c x i)*D z x i)-d x*v x/(v x+τ)) := by
  dsimp only
  intro hWeak
  let D := fun (u : SpaceModel → ℝ) x i => fderiv ℝ u x (horizonWrittenBasis i)
  let a := fun x (i : Fin 3) => ∑ j, A x i j*D v x j
  let z := fun y => Real.log ((m+(τ:ℝ))/(v y+τ))
  let F := fun x => horizonWrittenAD (A x) (fderiv ℝ z x)+horizonWrittenJ (b x) (v x) τ
  let P := fun x i => -(a x i+b x i*v x)/(v x+τ)
  have hτ₀ : (0:ℝ) < τ := hτ
  have hM : 0 < m+(τ:ℝ) := add_pos hm hτ₀
  have h := horizon_log_weak_of_rough_divergence_with_source horizonWrittenBasis a b c d K v ψ
    hv hψ hV hψPos hψB hψS τ hτ hWeak
  have hEq : (fun x => -(∑ i, P x i*D ψ x i) -
    ψ x*((∑ i, (P x i+c x i)*(-D v x i/(v x+τ)))-d x*v x/(v x+τ))) =ᵐ[(volume:Measure SpaceModel)]
    (fun x => -inner ℝ (F x) (horizonWrittenDualVector (fderiv ℝ ψ x)) -
      ψ x*((∑ i, ((F x) i+c x i)*D z x i)-d x*v x/(v x+τ))) := by
    filter_upwards [hv.ae_differentiableAt (μ:=(volume : Measure SpaceModel))] with x hx
    have hn : 0 < v x+(τ:ℝ) := add_pos_of_nonneg_of_pos (hV x) hτ₀
    have hp (i : Fin 3) : (F x) i = P x i :=
      horizon_moser_actual_log_flux_coordinate (A x) (b x) v hx hn hM i
    have hz (i : Fin 3) : D z x i = -D v x i/(v x+τ) :=
      horizon_log_gradient hx hn hM (horizonWrittenBasis i)
    rw [horizon_written_dual_inner_read]
    change -(∑ i, P x i*D ψ x i) -
      ψ x*((∑ i, (P x i+c x i)*(-D v x i/(v x+τ)))-d x*v x/(v x+τ)) =
      -(∑ i, (F x) i*D ψ x i) -
      ψ x*((∑ i, ((F x) i+c x i)*D z x i)-d x*v x/(v x+τ))
    simp only [hp,hz]
  exact h.trans_eq (integral_congr_ae hEq)

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_log_flux_coordinate
#print axioms EMClassification.horizon_moser_actual_log_divergence_vector_test