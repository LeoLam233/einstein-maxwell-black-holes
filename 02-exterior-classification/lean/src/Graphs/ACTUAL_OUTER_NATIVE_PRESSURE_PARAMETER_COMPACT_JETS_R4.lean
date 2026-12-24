import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_TRUE_CINFTY_SLOPE_ROOM
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function Matrix Metric
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Exact finite data read from the normalized physical annulus:
the true inverse orbit matrix, sqrt det, Λ/R, σ, translated shift, and slope.
The inverse and determinant factor are actual slots, not new coefficients
chosen after the solution is known. -/
abbrev ActualOuterAnnularPressureData :=
  (((Ix3→Ix3→ℝ) × ℝ) × (ℝ×ℝ)) × ((Ix3→ℝ) × (Ix3→ℝ))

def actualOuterPressureDataNormSquare (z : ActualOuterAnnularPressureData) : ℝ :=
  (z.1.2.1)^2*(z.1.2.2)^2 *
    ((z.2.2+z.2.1) ⬝ᵥ ((z.1.1.1 : Matrix Ix3 Ix3 ℝ) *ᵥ (z.2.2+z.2.1)))

def actualOuterPressureDataRow (i : Ix3) (z : ActualOuterAnnularPressureData) : ℝ :=
  z.1.1.2 * (z.1.2.2/Real.sqrt (1-actualOuterPressureDataNormSquare z)) *
    ((z.1.1.1 : Matrix Ix3 Ix3 ℝ) *ᵥ (z.2.2+z.2.1)) i

def actualOuterSameNativePressureData
    (γ : Matrix Ix3 Ix3 ℝ) (l σ : ℝ) (θ p : Ix3→ℝ) :
    ActualOuterAnnularPressureData :=
  let J : Matrix Ix3 Ix3 ℝ := γ⁻¹
  ((((fun i j=>J i j),Real.sqrt γ.det),(l,σ)),(θ,p))

theorem actualOuter_parameter_data_reads_exactly_same_native_pressure
    (γ : Matrix Ix3 Ix3 ℝ) (l σ : ℝ) (θ p : Ix3→ℝ) (i : Ix3) :
    let D := actualOuterSameNativePressureData γ l σ θ p
    actualOuterPressureDataNormSquare D=actualOuterNativePressureNormSquare γ l σ θ p ∧
    actualOuterPressureDataRow i D=actualOuterNativePressureRow γ l σ θ p i := by
  intro D
  have q : actualOuterPressureDataNormSquare D=actualOuterNativePressureNormSquare γ l σ θ p := by
    unfold D actualOuterPressureDataNormSquare actualOuterNativePressureNormSquare actualOuterSameNativePressureData
    rfl
  refine ⟨q,?_⟩
  unfold actualOuterPressureDataRow actualOuterNativePressureRow
  rw [q]
  rfl

private theorem actualOuter_pressureData_univ_sum
    {I : Type*} [Fintype I] (f : I→ActualOuterAnnularPressureData→ℝ)
    (h : ∀ i,ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (fun z=>∑ i,f i z) := by
  classical
  have F (s : Finset I) : ContDiff ℝ ∞ (fun z=>∑ i∈s,f i z) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiff_const (c:=(0:ℝ)))
    | @insert i s hi H => simp only [Finset.sum_insert hi]; exact (h i).add H
  exact F Finset.univ

theorem actualOuter_parameter_pressure_room_has_true_smooth_rows :
    ContDiff ℝ ∞ actualOuterPressureDataNormSquare ∧
    IsOpen {z | 0<1-actualOuterPressureDataNormSquare z} ∧
    ∀ i,ContDiffOn ℝ ∞ (actualOuterPressureDataRow i)
      {z | 0<1-actualOuterPressureDataNormSquare z} := by
  let V := ActualOuterAnnularPressureData
  let U := {z : V | 0<1-actualOuterPressureDataNormSquare z}
  let w := fun z : V=>z.2.2+z.2.1
  let p := fun z : V=>z.1.2.1
  let s := fun z : V=>z.1.2.2
  let D := fun z : V=>z.1.1.2
  let H := fun z : V=>(z.1.1.1 : Matrix Ix3 Ix3 ℝ)
  let W := fun z : V=>H z *ᵥ w z
  have proj (i : Ix3) : ContDiff ℝ ∞ (fun v : Ix3→ℝ=>v i) :=
    by
      let L : (Ix3→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj i
      exact L.contDiff
  have hs : ContDiff ℝ ∞ s := contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hp : ContDiff ℝ ∞ p := contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hD : ContDiff ℝ ∞ D := contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have hw (i : Ix3) : ContDiff ℝ ∞ (fun z=>w z i) :=
    ((proj i).comp (contDiff_snd.comp contDiff_snd)).add
      ((proj i).comp (contDiff_fst.comp contDiff_snd))
  have hH (i j : Ix3) : ContDiff ℝ ∞ (fun z=>H z i j) := by
    let M : (Ix3→Ix3→ℝ)→L[ℝ](Ix3→ℝ) := ContinuousLinearMap.proj i
    exact (proj j).comp (M.contDiff.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)))
  have hW (i : Ix3) : ContDiff ℝ ∞ (fun z=>W z i) := by
    change ContDiff ℝ ∞ (fun z=>∑ j : Ix3,H z i j*w z j)
    exact actualOuter_pressureData_univ_sum _ (fun j=>(hH i j).mul (hw j))
  have q : ContDiff ℝ ∞ actualOuterPressureDataNormSquare := by
    change ContDiff ℝ ∞ (fun z : V=>p z^2*s z^2*(∑ i : Ix3,w z i*W z i))
    exact ((hp.pow 2).mul (hs.pow 2)).mul
      (actualOuter_pressureData_univ_sum _ (fun i=>(hw i).mul (hW i)))
  have c : ContDiff ℝ ∞ (fun z=>1-actualOuterPressureDataNormSquare z) := contDiff_const.sub q
  have Uo : IsOpen U := isOpen_lt continuous_const c.continuous
  refine ⟨q,Uo,fun i=>?_⟩
  have P : ContDiffOn ℝ ∞ (fun z=>Real.sqrt (1-actualOuterPressureDataNormSquare z)) U :=
    c.contDiffOn.sqrt (fun z hz=>(show 0<1-actualOuterPressureDataNormSquare z from hz).ne')
  exact (hD.contDiffOn.mul (hs.contDiffOn.div P (fun z hz=>
    (Real.sqrt_pos.mpr (show 0<1-actualOuterPressureDataNormSquare z from hz)).ne'))).mul
      (hW i).contDiffOn

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_parameter_data_reads_exactly_same_native_pressure
#print axioms EMClassification.Tod4.actualOuter_parameter_pressure_room_has_true_smooth_rows
