import integration_tod3.SpinActualAugmentedScalarSystem
import integration_tod3.SpinActualPhysicalSupportedHMinusOne

/-! The original weighted Dirac annihilator supplies the four-real-
component scalar-principal system used in the higher-order ladder.
The coefficients are the actual lower endomorphism rows of the
same D² in the chart; no new physical field is introduced. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function MeasureTheory TopologicalSpace SpinWeak SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

abbrev SpinRealSlot := Fin 2×Bool

def readSpinRealSlot (z : Spin) (a : SpinRealSlot) : ℝ :=
  if a.2 then (z a.1).im else (z a.1).re

def spinRealSlotTest (a : SpinRealSlot) : Spin :=
  fun j=>if j=a.1 then (if a.2 then Complex.I else 1) else 0

theorem spinRealSlotTest_pair (z : Spin) (a : SpinRealSlot) :
    hRe z (spinRealSlotTest a)=readSpinRealSlot z a := by
  rcases a with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [hRe,spinRealSlotTest,readSpinRealSlot]

theorem spinRealSlotRow_exact (u W : CubePoint→Spin) (x : CubePoint) :
    actualScalarRow (fun b y=>readSpinRealSlot (W y) b)
      (fun b y=>readSpinRealSlot (u y) b) x=hRe (u x) (W x) := by
  simp only [actualScalarRow,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,
    readSpinRealSlot,hRe]
  simp
  ring

theorem spinRealSlot_smooth (u : CubePoint→Spin)
    (h : ∀ a,ContDiff ℝ ∞ (fun x=>u x a)) (a : SpinRealSlot) :
    ContDiff ℝ ∞ (fun x=>readSpinRealSlot (u x) a) := by
  rcases a with ⟨i,b⟩
  cases b
  · exact Complex.reCLM.contDiff.comp (h i)
  · exact Complex.imCLM.contDiff.comp (h i)

set_option maxHeartbeats 1700000 in
theorem actual_weighted_Dirac_four_real_system
    (Ω : Opens CubePoint) (u : CubePoint→Spin)
    (V : Fin 3→CubePoint→Tangent) (B : CubePoint→SpinMat)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun x=>B x a b))
    (ρ : CubePoint→ℝ) (hρ : ContDiff ℝ ∞ ρ) (pos : ∀ x,0<ρ x)
    (u₂ : writtenSpinLocalL2 Ω u)
    (D : ∀ z,ActualSpinChartTest Ω z→
      ∫ x,ρ x*hRe (u x) (writtenSpinDirac (actualFrameDiracMatrix V) B z x) ∂cubeLebesgue=0) :
    ∃ S : ActualScalarDivergenceSystem SpinRealSlot Ω (writtenSpinInverseGram V),
      S.u=fun a x=>readSpinRealSlot (u x) a := by
  let A := actualFrameDiracMatrix V
  let c := fun x=>(ρ x)⁻¹
  let B' := densityAdjustedDiracLower A B ρ c
  have hA := actualFrameDiracMatrix_smooth V hV
  have hc : ContDiff ℝ ∞ c := hρ.inv (fun x=>(pos x).ne')
  have Q := actual_weighted_dirac_to_plain_chart A B ρ c u hc
    (fun x (_ : x∈Ω)=>mul_inv_cancel₀ (pos x).ne') D
  have G := densityAdjustedDiracLower_smooth A B ρ c hρ hc hA hB
  let U := fun a x=>readSpinRealSlot (u x) a
  let Z := fun a b x=>readSpinRealSlot (writtenSpinLowerZero A B' x (spinRealSlotTest a)) b
  let F := fun i a b x=>readSpinRealSlot (writtenSpinLowerOne V A B' i x (spinRealSlotTest a)) b
  have UL (a : SpinRealSlot) : MemLp (U a) 2 (cubeLebesgue.restrict Ω) := by
    rcases a with ⟨i,b⟩
    cases b
    · exact (u₂ i).1
    · exact (u₂ i).2
  have zS (a b : SpinRealSlot) : ContDiff ℝ ∞ (Z a b) :=
    spinRealSlot_smooth _ (writtenSpinLowerZero_smooth_fixed A B' (spinRealSlotTest a) hA G) b
  have fS (i : Fin 3) (a b : SpinRealSlot) : ContDiff ℝ ∞ (F i a b) :=
    spinRealSlot_smooth _ (writtenSpinLowerOne_smooth_fixed V A B' (spinRealSlotTest a) hV hA G i) b
  have Eq (a : SpinRealSlot) : weakChartDivergenceEquation cubeLebesgue Ω (writtenSpinInverseGram V)
      (U a) (actualScalarRow (Z a) U) (fun i=>actualScalarRow (F i a) U) := by
    have E := (actual_weak_Dirac_component_divergence_source V B' u (spinRealSlotTest a) hV G
      (writtenSpinLocalL2_locallyIntegrable u₂) Q).2.2.2
    have X : U a=(fun x=>hRe (u x) (spinRealSlotTest a)) :=
      funext (fun x=>(spinRealSlotTest_pair (u x) a).symm)
    have Y : actualScalarRow (Z a) U=
        (fun x=>hRe (u x) (writtenSpinLowerZero A B' x (spinRealSlotTest a))) :=
      funext (spinRealSlotRow_exact u _)
    have J : (fun i=>actualScalarRow (F i a) U)=
        (fun i x=>hRe (u x) (writtenSpinLowerOne V A B' i x (spinRealSlotTest a))) :=
      funext (fun i=>funext (spinRealSlotRow_exact u _))
    rw [X,Y,J]
    exact E
  exact ⟨⟨U,Z,F,UL,zS,fS,Eq⟩,rfl⟩

#print axioms spinRealSlotRow_exact
#print axioms actual_weighted_Dirac_four_real_system
end
end EMClassification.Tod3.SpinClifford
