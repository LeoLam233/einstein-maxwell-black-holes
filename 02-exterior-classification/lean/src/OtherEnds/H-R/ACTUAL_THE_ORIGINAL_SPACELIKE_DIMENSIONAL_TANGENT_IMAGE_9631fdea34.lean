import TOD6_OTHER_END_ACTUAL_CUT_TRANSVERSE_AXIS_FRAME
import Mathlib.Analysis.Calculus.FDeriv.Prod
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The selected true null tangent is used only as a transverse direction
for a local product; its second inverse coordinate defines the SAME cut. -/
theorem the_same_exact_smooth_cut_defining_germ_normalized_on_the_given_transverse_column_has_kernel_exactly_the_original_immersion_tangent_range
    (c : E → V) (x : E) (hc : ContDiffAt ℝ ∞ c x)
    (k : V) (hInj : Injective (fderiv ℝ c x))
    (hk : ∀ y : E, fderiv ℝ c x y ≠ k)
    (hDim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ V) :
    ∃ ρ : V → ℝ, ρ (c x) = 0 ∧ ContDiffAt ℝ ∞ ρ (c x) ∧ fderiv ℝ ρ (c x) k = 1 ∧
      (∀ w : V, fderiv ℝ ρ (c x) w = 0 ↔ ∃v:E, fderiv ℝ c x v = w) ∧
      (∀ᶠ y in 𝓝 x, ρ (c y) = 0) ∧
      ∀ O ∈ 𝓝 x, ∀ᶠ p in 𝓝 (c x), ρ p = 0 → p ∈ c '' O := by
  let L := fderiv ℝ c x
  obtain ⟨B,hB⟩ := other_end_original_cut_tangent_plus_transverse_axis_equiv L hInj k hk hDim
  let q : E × ℝ := (x,0)
  let G := fun z : E × ℝ => c z.1 + z.2 • k
  have hG : ContDiffAt ℝ ∞ G q :=
    (hc.comp q contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  let D : (E × ℝ) →L[ℝ] V :=
    L.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight k
  have hD : HasFDerivAt G D q :=
    ((hc.differentiableAt (by simp)).hasFDerivAt.comp q (f:=Prod.fst)
      (hasFDerivAt_fst (p:=q))).add ((hasFDerivAt_snd (p:=q)).smul_const k)
  have hLad : D = B.toContinuousLinearMap := by
    apply DFunLike.ext
    intro z
    exact (hB z).symm
  have hGD : HasFDerivAt G B.toContinuousLinearMap q := hLad ▸ hD
  have hGq : G q = c x := by simp [G,q]
  let K := hG.toOpenPartialHomeomorph G hGD (by simp)
  have hs : q ∈ K.source := hG.mem_toOpenPartialHomeomorph_source hGD (by simp)
  have hK : ∀ z, K z = G z := fun _ => rfl
  have hInv : ContDiffAt ℝ ∞ K.symm (c x) := by
    rw [←hGq]
    exact hG.to_localInverse hGD (by simp)
  let ρ := fun v => (K.symm v).2
  have hρ : ContDiffAt ℝ ∞ ρ (c x) := contDiffAt_snd.comp _ hInv
  have he : (Prod.snd : E × ℝ → ℝ) =ᶠ[𝓝 q] ρ ∘ G := by
    filter_upwards [K.open_source.mem_nhds hs] with z hz
    change z.2 = (K.symm (G z)).2
    rw [←hK,K.left_inv hz]
  have h0 : ρ (c x) = 0 := by
    change (K.symm (c x)).2 = 0
    rw [←hGq,←hK,K.left_inv hs]
  have hρD : HasFDerivAt ρ (fderiv ℝ ρ (c x)) (G q) := by rw [hGq]; exact (hρ.differentiableAt (by simp)).hasFDerivAt
  have hh := hρD.comp q hGD
  have hhd := (hasFDerivAt_snd (𝕜:=ℝ) (p:=q)).congr_of_eventuallyEq he.symm
  have hder := hh.unique hhd
  have ht := congrArg (fun A : E × ℝ →L[ℝ] ℝ => A (0,1)) hder
  change fderiv ℝ ρ (c x) (B (0,1)) = 1 at ht
  rw [hB] at ht
  simp only [map_zero,one_smul,zero_add] at ht
  have component(b:E×ℝ):fderiv ℝ ρ (c x) (B b)=b.2:=congrArg (fun A:E×ℝ→L[ℝ]ℝ=>A b) hder
  have ker(w:V):fderiv ℝ ρ (c x) w=0 ↔ ∃v:E,L v=w:=by
    constructor
    · intro hw
      let b:=B.symm w
      have read:B b=w:=B.apply_symm_apply w
      have beta:=component b
      rw [read,hw] at beta
      refine ⟨b.1,?_⟩
      have raw:=hB b
      rw [read,←beta,zero_smul,add_zero] at raw
      exact raw.symm
    · rintro ⟨v,rfl⟩
      have raw:B (v,(0:ℝ))=L v:=by rw [hB];simp
      have row:=component (v,(0:ℝ))
      rw [raw] at row
      exact row
  refine ⟨ρ,h0,hρ,ht,ker,?_,?_⟩
  · have hT : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 x) (𝓝 q) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hT.eventually he] with y hy
    simpa [G] using hy.symm
  · intro O hO
    have htgt : c x ∈ K.target := by
      rw [←hGq,←hK]
      exact K.map_source hs
    have hcInv : Tendsto (fun v => (K.symm v).1) (𝓝 (c x)) (𝓝 x) := by
      have hc := continuous_fst.continuousAt.comp hInv.continuousAt
      change Tendsto (fun v => (K.symm v).1) _ (𝓝 (K.symm (c x)).1) at hc
      have heq : K q = c x := hGq
      have hq' : K.symm (c x) = q := by rw [←heq,K.left_inv hs]
      simpa only [hq'] using hc
    filter_upwards [K.open_target.mem_nhds htgt,hcInv hO] with p hp hOp
    intro hp0
    have hread := K.right_inv hp
    rw [hK] at hread
    refine ⟨(K.symm p).1,hOp,?_⟩
    simpa only [G,show (K.symm p).2 = 0 from hp0,zero_smul,add_zero] using hread

end
end EMClassification
#print axioms EMClassification.the_same_exact_smooth_cut_defining_germ_normalized_on_the_given_transverse_column_has_kernel_exactly_the_original_immersion_tangent_range
