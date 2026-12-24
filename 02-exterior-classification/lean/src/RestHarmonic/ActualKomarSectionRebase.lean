import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import integration_tod3.RestActualNoInnerProperRadius

/-! Fix the outer Komar section to the same harmonic time cut.
Only the true orbit marking is initially shared. A real height
difference is supported away from the inner region and used to
shear the one global orbit product. No decay of that height or
its derivatives is needed for this construction. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {M Y : Type*}
  [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Y]

omit [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Y] in
theorem rest_mass_actual_compose_end_clock_by_true_cutoff
    (O : Set Y) (Oo : IsOpen O) (χ a : Y→ℝ)
    (χC : ContMDiff CutModel RModel ∞ χ) (aC : ContMDiffOn CutModel RModel ∞ a O)
    (off : ∀ q∉O,χ=ᶠ[𝓝 q](fun _=>0)) :
    ContMDiff CutModel RModel ∞ (fun q=>χ q*a q) := by
  intro q
  by_cases h : q∈O
  · exact χC.contMDiffAt.mul ((aC q h).contMDiffAt (Oo.mem_nhds h))
  · have E : (fun q=>χ q*a q)=ᶠ[𝓝 q](fun _=>0) := (off q h).mono (fun y H=>by change χ y=0 at H; change χ y*a y=0; rw [H,zero_mul])
    exact contMDiffAt_const.congr_of_eventuallyEq E

def restMassActualStationarySectionShear (w : Y→ℝ) : (ℝ×Y) ≃ (ℝ×Y) where
  toFun := fun p=>(p.1+w p.2,p.2)
  invFun := fun p=>(p.1-w p.2,p.2)
  left_inv := by rintro ⟨t,q⟩; simp
  right_inv := by rintro ⟨t,q⟩; simp

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Y] in
theorem rest_mass_actual_komar_section_matches_same_harmonic_cut
    (e : M≃ℝ×Y) (eC : ContMDiff STModel (RModel.prod CutModel) ∞ e)
    (iC : ContMDiff (RModel.prod CutModel) STModel ∞ e.symm)
    (σ : Y→M) (O Tail : Set Y) (Oo : IsOpen O) (Tsub : Tail⊆O)
    (σC : ContMDiffOn CutModel STModel ∞ σ O)
    (orbit : ∀ q∈O,(e (σ q)).2=q)
    (χ : Y→ℝ) (χC : ContMDiff CutModel RModel ∞ χ)
    (χoff : ∀ q∉O,χ=ᶠ[𝓝 q](fun _=>0)) (χfar : ∀ q∈Tail,χ q=1) :
    ∃ s : (ℝ×Y)≃M,
      ContMDiff (RModel.prod CutModel) STModel ∞ s ∧
      ContMDiff STModel (RModel.prod CutModel) ∞ s.symm ∧
      (∀ t q,(e (s (t,q))).2=q) ∧
      (∀ t q,(e (s (t,q))).1=t+(e (s (0,q))).1) ∧
      ∀ q∈Tail,s (0,q)=σ q := by
  let a := fun q=>(e (σ q)).1
  let w := fun q=>χ q*a q
  have aC : ContMDiffOn CutModel RModel ∞ a O := by
    have Z : ContMDiffOn STModel RModel ∞ (fun z : M=>(e z).1) (Set.univ : Set M) :=
      (contMDiff_fst.comp eC).contMDiffOn
    exact Z.comp σC (fun _ _=>mem_univ _)
  have wC : ContMDiff CutModel RModel ∞ w :=
    rest_mass_actual_compose_end_clock_by_true_cutoff O Oo χ a χC aC χoff
  let h := restMassActualStationarySectionShear w
  have hC : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ h :=
    (contMDiff_fst.add (wC.comp contMDiff_snd)).prodMk contMDiff_snd
  have hIC : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ h.symm :=
    (contMDiff_fst.sub (wC.comp contMDiff_snd)).prodMk contMDiff_snd
  let s := h.trans e.symm
  refine ⟨s,iC.comp hC,hIC.comp eC,?_,?_,?_⟩
  · intro t q
    change (e (e.symm (t+w q,q))).2=q
    rw [e.apply_symm_apply]
  · intro t q
    change (e (e.symm (t+w q,q))).1=t+(e (e.symm (0+w q,q))).1
    simp only [e.apply_symm_apply,zero_add]
  · intro q hq
    apply e.injective
    change e (e.symm (0+w q,q))=e (σ q)
    rw [e.apply_symm_apply,zero_add]
    apply Prod.ext
    · change χ q*a q=_
      rw [χfar q hq,one_mul]
    · exact (orbit q (Tsub hq)).symm

#print axioms rest_mass_actual_compose_end_clock_by_true_cutoff
#print axioms rest_mass_actual_komar_section_matches_same_harmonic_cut
end
end EMClassification.Tod3.RestHarmonic
