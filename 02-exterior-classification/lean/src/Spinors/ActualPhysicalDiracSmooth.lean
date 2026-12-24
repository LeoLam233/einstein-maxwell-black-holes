import integration_tod3.SpinActualPhysicalDiracScalarSystem
import integration_tod3.SpinActualScalarSystemTranslatedSmooth
import integration_tod3.SpinActualInverseGramCoercivity

/-! C30R L5022–33, on the original physical local chart: a weighted
L² weak Dirac annihilator with a true frame has a same-a.e. smooth
two-spinor representative near each point. The auxiliary unit
regularization cell is not an assumption on the physical chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function MeasureTheory TopologicalSpace SpinWeak SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

set_option maxHeartbeats 1800000 in
theorem actual_weighted_Dirac_annihilator_smooth_at
    (Ω : Opens CubePoint) (x : CubePoint) (xΩ : x∈Ω)
    (u : CubePoint→Spin) (V : Fin 3→CubePoint→Tangent) (B : CubePoint→SpinMat)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun y=>V i y j))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun y=>B y a b))
    (indep : LinearIndependent ℝ (fun i=>V i x))
    (ρ : CubePoint→ℝ) (hρ : ContDiff ℝ ∞ ρ) (pos : ∀ y,0<ρ y)
    (u₂ : writtenSpinLocalL2 Ω u)
    (D : ∀ z,ActualSpinChartTest Ω z→
      ∫ y,ρ y*hRe (u y) (writtenSpinDirac (actualFrameDiracMatrix V) B z y) ∂cubeLebesgue=0) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆Ω ∧
      ∃ q : CubePoint→Spin,(∀ i,ContDiffOn ℝ ∞ (fun y=>q y i) W) ∧
        q =ᵐ[cubeLebesgue.restrict W] u := by
  let M := writtenSpinInverseGram V
  have cM := writtenSpinInverseGram_smooth V hV
  have sM (y : CubePoint) (i j : Fin 3) : M i j y=M j i y := by
    change dot (V i y) (V j y)=dot (V j y) (V i y)
    unfold dot
    ring
  obtain ⟨U,xU,κ,κ₀,ell⟩ := actual_local_inverseGram_coercivity V
    (fun i j=>(hV i j).continuous) x indep
  let V₀ : Opens CubePoint := ⟨(Ω : Set CubePoint)∩U,Ω.isOpen.inter U.isOpen⟩
  have xV : x∈V₀ := ⟨xΩ,xU⟩
  obtain ⟨S,rS⟩ := actual_weighted_Dirac_four_real_system Ω u V B hV hB ρ hρ pos u₂ D
  let S₀ := actualScalarDivergenceSystem_restrict S (show (V₀ : Set CubePoint)⊆Ω from inter_subset_left)
  have R (b : SpinRealSlot) := actual_scalar_system_smooth_any_chart_point V₀ x xV M cM
    (fun y _=>sM y) κ κ₀ (fun y hy=>ell y hy.2) S₀ b
  choose W hW V₁ q cq aeQ using R
  let P : Opens CubePoint := ⟨⋂ b : SpinRealSlot,(W b : Set CubePoint),
    isOpen_iInter_of_finite (fun b=>(W b).isOpen)⟩
  have pW (b : SpinRealSlot) : (P : Set CubePoint)⊆W b := iInter_subset _ _
  have xp : x∈P := mem_iInter.mpr hW
  have pΩ : (P : Set CubePoint)⊆Ω := ((pW (0,false)).trans (V₁ (0,false))).trans inter_subset_left
  let qS := fun y i=>(q (i,false) y:ℂ)+(q (i,true) y:ℂ)*Complex.I
  have cqS (i : Fin 2) : ContDiffOn ℝ ∞ (fun y=>qS y i) P := by
    have E (b : Bool) : ContDiffOn ℝ ∞ (fun y=>(q (i,b) y:ℂ)) P :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn ((cq (i,b)).mono (pW (i,b)))
    exact (E false).add ((E true).mul contDiffOn_const)
  refine ⟨P,xp,pΩ,qS,cqS,?_⟩
  have eqA (b : SpinRealSlot) :
      q b =ᵐ[cubeLebesgue.restrict P] fun y=>readSpinRealSlot (u y) b := by
    have J := ae_restrict_of_ae_restrict_of_subset (pW b) (aeQ b)
    change q b =ᵐ[cubeLebesgue.restrict P] S.u b at J
    rw [rS] at J
    exact J
  have E := ae_all_iff.mpr eqA
  filter_upwards [E] with y hy
  funext k
  have R₀ := hy (k,false)
  have R₁ := hy (k,true)
  change q (k,false) y=(u y k).re at R₀
  change q (k,true) y=(u y k).im at R₁
  change (q (k,false) y:ℂ)+(q (k,true) y:ℂ)*Complex.I=u y k
  rw [R₀,R₁,Complex.re_add_im]

#print axioms actual_weighted_Dirac_annihilator_smooth_at
end
end EMClassification.Tod3.SpinClifford
