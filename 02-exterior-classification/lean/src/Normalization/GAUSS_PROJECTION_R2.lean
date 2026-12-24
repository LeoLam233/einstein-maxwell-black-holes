import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL
import Mathlib.Tactic.LinearCombination

/-! Exact normal/tangential decomposition of the true second jet
of the spacelike initial embedding, before any AF rate is used. -/
namespace EMClassification
open Set Function Filter
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 3700
set_option maxHeartbeats 2800000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_original_normal_tangent_span (B : ChartBilinear) (N : F) (J : E→L[ℝ]F)
    (hN : B N N= -1) (orth : ∀a,B N (J a)=0) (inj : Function.Injective J) :
    ∀u:F,∃ (s : ℝ) (a : E),u=s • N+J a := by
  let M : ℝ×E→ₗ[ℝ]F :=
    { toFun := fun v=>v.1 • N+J v.2
      map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add];abel
      map_smul' := by intro x y; simp only [Prod.smul_fst,Prod.smul_snd,smul_smul,smul_add,map_smul,
        smul_eq_mul,RingHom.id_apply] }
  have I : Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro v hv
    change v.1 • N+J v.2=0 at hv
    have P := congrArg (B N) hv
    rw [map_add,map_smul,smul_eq_mul,hN,orth,map_zero,add_zero,mul_neg_one] at P
    have s : v.1=0 := neg_eq_zero.mp P
    rw [s,zero_smul,zero_add,←map_zero J] at hv
    exact Prod.ext s (inj hv)
  have dim : Module.finrank ℝ (ℝ×E)=Module.finrank ℝ F := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  have T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=M) dim).mp I
  intro u
  obtain ⟨⟨s,a⟩,h⟩ := T u
  exact ⟨s,a,h.symm⟩

theorem norm_cut_normal_projection_actual (G : Cov2) (j : E→F) (x : E) (N : F)
    (Γ : E→E→E) (u v : E)
    (sym : ∀v w,chartB G (j x) v w=chartB G (j x) w v)
    (nondeg : ∀v,(∀w,chartB G (j x) w v=0)→v=0)
    (hN : chartB G (j x) N N= -1)
    (orth : ∀a,chartB G (j x) N (fderiv ℝ j x a)=0)
    (inj : Injective (fderiv ℝ j x))
    (tangent : ∀a,chartB G (j x) (fderiv ℝ j x a) (immersionSecond G j x u v)=
      chartB G (j x) (fderiv ℝ j x a) (fderiv ℝ j x (Γ u v))) :
    immersionSecond G j x u v = fderiv ℝ j x (Γ u v)+
      (-chartB G (j x) N (immersionSecond G j x u v)) • N := by
  let B := chartB G (j x)
  let J := fderiv ℝ j x
  let S := immersionSecond G j x u v
  let k := -B N S
  let Y := S-(J (Γ u v)+k • N)
  have hZ : Y=0 := by
    apply nondeg Y
    intro z
    obtain ⟨s,a,e⟩ := norm_original_normal_tangent_span B N J hN orth inj z
    have na : B (J a) N=0 := (sym _ _).trans (orth a)
    have Nb : B N Y=0 := by
      have NN : B N N = -1 := hN
      have Nt : B N (J (Γ u v))=0 := orth _
      unfold Y k
      simp only [map_sub,map_add,map_smul,smul_eq_mul,NN,Nt,zero_add]
      ring
    have Ja : B (J a) Y=0 := by
      unfold Y
      simp only [map_sub,map_add,map_smul,smul_eq_mul,na,mul_zero,add_zero]
      exact sub_eq_zero.mpr (tangent a)
    rw [e,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,Nb,Ja,mul_zero,add_zero]
  exact sub_eq_zero.mp hZ

end
end EMClassification
#print axioms EMClassification.norm_original_normal_tangent_span
#print axioms EMClassification.norm_cut_normal_projection_actual
