import TOD2_NORM_GAUSS_METRIC
import TOD2_NORM_GAUSS_PROJECTION_R2

/-! The tangential connection in Gauss–Codazzi is the
Christoffel connection of the unchanged original spatial data,
not an unconstrained projected tensor. -/
namespace EMClassification
open Set Function Filter
open scoped Matrix
open scoped ContDiff Topology Manifold BigOperators
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 3400000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normCutKoszulCov (h : SpatialCov2) (x A B : E) (i : Ix3) : ℝ :=
  (endMatrixPair (endMatrixDiff h x A) B (endUnitAxis i)+
    endMatrixPair (endMatrixDiff h x B) A (endUnitAxis i)-
    endMatrixPair (endMatrixDiff h x (endUnitAxis i)) A B)/2

def normCutIntrinsicGamma (h : SpatialCov2) (x A B : E) : E :=
  WithLp.toLp 2 ((h x)⁻¹ *ᵥ normCutKoszulCov h x A B)

theorem norm_endPair_axis_left (a : Matrix Ix3 Ix3 ℝ) (i : Ix3) (v : E) :
    endMatrixPair a (endUnitAxis i) v=(a *ᵥ (fun j=>v j)) i := by
  have e (r j : Ix3) : endUnitAxis r j=(if r=j then 1 else 0) := rfl
  unfold endMatrixPair Matrix.mulVec dotProduct
  simp only [e,mul_ite,ite_mul,zero_mul,mul_zero,mul_one]
  rw [Finset.sum_comm]
  simp

theorem norm_cut_Koszul_cov_read (h : SpatialCov2) (x A B : E) (i : Ix3)
    (hinv : IsUnit (h x).det) :
    endMatrixPair (h x) (endUnitAxis i) (normCutIntrinsicGamma h x A B)=
      normCutKoszulCov h x A B i := by
  rw [norm_endPair_axis_left]
  change ((h x) *ᵥ ((h x)⁻¹ *ᵥ normCutKoszulCov h x A B)) i = _
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hinv,Matrix.one_mulVec]

theorem norm_cut_true_metric_all_slots (G : Cov2) (j : E→F) (h : SpatialCov2)
    (x U V : E) (eq : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k)) :
    endMatrixPair (h x) U V=chartB G (j x) (fderiv ℝ j x U) (fderiv ℝ j x V) := by
  have q := endMatrixPair_pullback (chartB G (j x)) (fderiv ℝ j x) U V
  rw [show h x=(fun i k=>immersionMetric G j x (endUnitAxis i) (endUnitAxis k)) from
    funext (fun i=>funext (eq i))]
  exact q

theorem norm_cut_immersion_injective_from_induced_det (G : Cov2) (j : E→F) (h : SpatialCov2)
    (x : E) (eq : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (hinv : IsUnit (h x).det) :
    Injective (fderiv ℝ j x) := by
  apply (fderiv ℝ j x).toLinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have J : fderiv ℝ j x v=0 := hv
  have V : (h x) *ᵥ (fun i=>v i)=0 := by
    funext i
    have A := norm_cut_true_metric_all_slots G j h x (endUnitAxis i) v eq
    rw [J,map_zero,norm_endPair_axis_left] at A
    exact A
  have b := congrArg (fun p:Ix3→ℝ=>(h x)⁻¹ *ᵥ p) V
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hinv,Matrix.one_mulVec,Matrix.mulVec_zero] at b
  have vv : v=0 := by ext k; exact congrFun b k
  rw [vv]
  exact Submodule.zero_mem _

theorem norm_cut_same_h_K_shape_split (G : Cov2) (j N : E→F) (h K : SpatialCov2) (x A B : E)
    (M : MetricConnectionAt G (j x)) (Gjet : MetricJetAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (eK : ∀i k,K x i k=-chartB G (j x) (N x) (immersionSecond G j x (endUnitAxis i) (endUnitAxis k)))
    (ed : ∀U V W,immersionDM G j x U V W=endMatrixPair (endMatrixDiff h x U) V W)
    (hN : chartB G (j x) (N x) (N x)= -1)
    (orth : ∀U,chartB G (j x) (N x) (fderiv ℝ j x U)=0)
    (nondeg : ∀v,(∀w,chartB G (j x) w v=0)→v=0)
    (hinv : IsUnit (h x).det) :
    immersionSecond G j x A B=(fderiv ℝ j x) (normCutIntrinsicGamma h x A B)+
        endMatrixPair (K x) A B • N x := by
  let W := normCutIntrinsicGamma h x A B
  let g := chartB G (j x)
  let J := fderiv ℝ j x
  let S := immersionSecond G j x A B
  have hk : endMatrixPair (K x) A B = -g (N x) S := by
    let D : F→L[ℝ]ℝ := -g (N x)
    let P : E→L[ℝ]E→L[ℝ]ℝ := (ContinuousLinearMap.compL ℝ E F ℝ D).comp (immersionSecond G j x)
    have e : K x=(fun i k=>P (endUnitAxis i) (endUnitAxis k)) := funext (fun i=>funext (eK i))
    rw [e,endMatrixPair_read]; rfl
  rw [hk]
  apply norm_cut_normal_projection_actual G j x (N x) (normCutIntrinsicGamma h x) A B
    M.symm nondeg hN orth (norm_cut_immersion_injective_from_induced_det G j h x eh hinv)
  intro U
  have slots (i : Ix3) : g (J (endUnitAxis i)) S = g (J (endUnitAxis i)) (J W) := by
    have P := norm_cut_real_tangential_koszul G j x A B (endUnitAxis i) M Gjet hj
    rw [ed,ed,ed] at P
    have Q := (norm_cut_true_metric_all_slots G j h x (endUnitAxis i) W eh).symm
    rw [norm_cut_Koszul_cov_read h x A B i hinv] at Q
    change 2*g (J (endUnitAxis i)) S=_ at P
    change g (J (endUnitAxis i)) (J W)=_ at Q
    rw [Q]
    unfold normCutKoszulCov
    linarith only [P]
  have u := sum_smul_endUnitAxis U
  change g (J U) S=g (J U) (J W)
  rw [←u]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,slots]

end
end EMClassification
#print axioms EMClassification.norm_cut_Koszul_cov_read
#print axioms EMClassification.norm_cut_immersion_injective_from_induced_det
#print axioms EMClassification.norm_cut_same_h_K_shape_split
