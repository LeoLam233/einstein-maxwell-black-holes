import TOD6_HORIZON_ACTUAL_NULL_SCREEN_PROJECTION
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizon_chartB_linear (B : ChartBilinear) : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel →ₗ[ℝ] ℝ where
  toFun v := (B v).toLinearMap
  map_add' a b := by ext w; simp
  map_smul' a b := by ext w; simp

@[simp] theorem horizon_chartB_linear_apply (B : ChartBilinear) (v w : SpaceTimeModel) :
    horizon_chartB_linear B v w = B v w := rfl


theorem horizon_normalize_positive_C1
    (B : SpaceModel → ChartBilinear) (v : SpaceModel → SpaceTimeModel) {x : SpaceModel}
    (hB : ContDiffAt ℝ 1 B x) (hv : ContDiffAt ℝ 1 v x)
    (hP : 0 < B x (v x) (v x)) :
    ContDiffAt ℝ 1 (fun y => horizonLorentzNormalize (horizon_chartB_linear (B y)) (v y)) x := by
  have hBV := (hB.clm_apply hv).clm_apply hv
  have hS := hBV.sqrt hP.ne'
  have hSI := hS.inv (Real.sqrt_pos.mpr hP).ne'
  apply (hSI.smul hv).congr_of_eventuallyEq
  filter_upwards [hBV.continuousAt.eventually (Ioi_mem_nhds hP)] with y hy
  simp only [horizonLorentzNormalize,horizon_chartB_linear_apply,abs_of_pos hy]; rfl

theorem horizon_actual_screen_C1_germ
    (B : SpaceModel → ChartBilinear) (k : SpaceModel → SpaceTimeModel) {x : SpaceModel}
    (hB : ContDiffAt ℝ 1 B x) (hk : ContDiffAt ℝ 1 k x)
    (hN : ∀ᶠ y in 𝓝 x, B y (k y) (k y) = 0 ∧ ∀ a b, B y a b = B y b a)
    {X Y t : SpaceTimeModel} (h : LightScreen (B x) (k x) X Y) (ht : B x (k x) t ≠ 0) :
    ∃ U V : SpaceModel → SpaceTimeModel, ContDiffAt ℝ 1 U x ∧ ContDiffAt ℝ 1 V x ∧
      U x = X ∧ V x = Y ∧ ∀ᶠ y in 𝓝 x, LightScreen (B y) (k y) (U y) (V y) := by
  let g := fun y => horizon_chartB_linear (B y)
  have hs := hN.self_of_nhds.2
  obtain ⟨n,hkn,hXn,hYn⟩ := h.transverse hs ht
  have hn : B x n (k x) = 1 := (hs _ _).trans hkn
  let a := fun y => horizon_screen_project (B y) (k y) n X
  let b := fun y => horizon_screen_project (B y) (k y) n Y
  have ha := horizon_screen_project_C1 B k n X hB hk (hkn.trans_ne one_ne_zero) (hn.trans_ne one_ne_zero)
  have hb := horizon_screen_project_C1 B k n Y hB hk (hkn.trans_ne one_ne_zero) (hn.trans_ne one_ne_zero)
  have ha₀ : a x = X := horizon_screen_project_self (B x) (k x) n X h.kX ((hs _ _).trans hXn)
  have hb₀ : b x = Y := horizon_screen_project_self (B x) (k x) n Y h.kY ((hs _ _).trans hYn)
  let U := fun y => horizonLorentzNormalize (g y) (a y)
  have haP : 0 < B x (a x) (a x) := by rw [ha₀,h.XX]; norm_num
  have hU := horizon_normalize_positive_C1 B a hB ha haP
  have hU₀ : U x = X := by simp only [U,ha₀,horizonLorentzNormalize,g,
    horizon_chartB_linear_apply,h.XX,abs_one,Real.sqrt_one,inv_one,one_smul]
  let c := fun y => horizonLorentzRemove (g y) (U y) (b y)
  have hUPC : B x (U x) (U x) = 1 := by rw [hU₀,h.XX]
  have hc : ContDiffAt ℝ 1 c x := hb.sub
    ((((hB.clm_apply hU).clm_apply hb).div ((hB.clm_apply hU).clm_apply hU)
      (hUPC.trans_ne one_ne_zero)).smul hU)
  have hc₀ : c x = Y := by
    have h := h.XY
    simp only [c,horizonLorentzRemove,g,horizon_chartB_linear_apply,hU₀,hb₀,h,zero_div,zero_smul,sub_zero]
  let V := fun y => horizonLorentzNormalize (g y) (c y)
  have hcP : 0 < B x (c x) (c x) := by rw [hc₀,h.YY]; norm_num
  have hV := horizon_normalize_positive_C1 B c hB hc hcP
  have hV₀ : V x = Y := by simp only [V,horizonLorentzNormalize,g,horizon_chartB_linear_apply,
    hc₀,h.YY,abs_one,Real.sqrt_one,inv_one,one_smul]
  have hAK : ContinuousAt (fun y => B y (k y) n) x :=
    ((hB.clm_apply hk).clm_apply (contDiffAt_const (c:=n))).continuousAt
  have hAV := ((hB.clm_apply ha).clm_apply ha).continuousAt
  have hCV := ((hB.clm_apply hc).clm_apply hc).continuousAt
  have hKN : ∀ᶠ y in 𝓝 x, B y (k y) n ≠ 0 :=
    hAK.eventually (isOpen_compl_singleton.mem_nhds (hkn.trans_ne one_ne_zero))
  have hApos : ∀ᶠ y in 𝓝 x, 0 < B y (a y) (a y) := hAV.eventually (Ioi_mem_nhds haP)
  have hCpos : ∀ᶠ y in 𝓝 x, 0 < B y (c y) (c y) := hCV.eventually (Ioi_mem_nhds hcP)
  refine ⟨U,V,hU,hV,hU₀,hV₀,?_⟩
  filter_upwards [hN,hKN,hApos,hCpos] with y hy hKY hap hcp
  have hNK : B y n (k y) ≠ 0 := (hy.2 _ _).trans_ne hKY
  have haK := (horizon_screen_project_perp (B y) (k y) n X hy.1 hKY hNK).1
  have hbK := (horizon_screen_project_perp (B y) (k y) n Y hy.1 hKY hNK).1
  have hUK : B y (k y) (U y) = 0 := horizonLorentzNormalize_ortho_left (g y) haK
  have hU1 : B y (U y) (U y) = 1 := horizonLorentzNormalize_pos (g y) hap
  have hcK : B y (k y) (c y) = 0 := horizonLorentzRemove_preserve (g y) hUK hbK
  have hcU : B y (U y) (c y) = 0 :=
    horizonLorentzRemove_self (g y) (hU1.trans_ne one_ne_zero) (b y)
  exact ⟨hUK,horizonLorentzNormalize_ortho_left (g y) hcK,hU1,
    horizonLorentzNormalize_pos (g y) hcp,horizonLorentzNormalize_ortho_left (g y) hcU⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_screen_C1_germ
