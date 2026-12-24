import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PHYSICAL_HEIGHT_JET_FAMILIES_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_TRUE_WRITTEN_COEFFICIENT_JETS_R4
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Pack all true smooth written coefficients of the filled ADM family
on the same closed ball used by the compact Schauder inverse. The
parameter expansion is exact before taking each actual spatial axis. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section

def ActualFillingHolderADMAtomsRead (S : Set SpaceModel) (α : ℝ)
    (g : SpaceModel→Matrix Ix4 Ix4 ℝ) (Z : SpaceModel→Ix3→ℝ)
    (A : ActualFillingHolderCoefficientJets S α) : Prop :=
  (∀ i j k x,(A.inv i j k).val.1 x=actualFillingADMInverseCoefficient g Z i j k x.val) ∧
  (∀ l i j k x,(A.invAxis l i j k).val.1 x=
    chartDirectional (endUnitAxis l) (actualFillingADMInverseCoefficient g Z i j k) x.val) ∧
  (∀ x,A.volume.val.1 x=Real.sqrt (-(g x.val).det)) ∧
  (∀ l x,(A.volumeAxis l).val.1 x=chartDirectional (endUnitAxis l) (fun y=>Real.sqrt (-(g y).det)) x.val)

theorem actualFilling_pack_all_same_adm_Holder_coefficients
    (O : Opens SpaceModel) (z : SpaceModel) (r α : ℝ)
    (r₁ : r≤1/2) (α₀ : 0<α) (α₁ : α≤1) (Sfit : closedBall z r⊆O)
    (g : SpaceModel→Matrix Ix4 Ix4 ℝ) (Z : SpaceModel→Ix3→ℝ)
    (gC : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (gN : ∀ x∈O,(g x).det<0) (ZC : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) O) :
    ∃ A : ActualFillingHolderCoefficientJets (closedBall z r) α,
      ActualFillingHolderADMAtomsRead (closedBall z r) α g Z A := by
  classical
  have u : ∀ x∈O,(g x).det≠0 := fun x hx=>(gN x hx).ne
  have sm (i j : Ix4) (k : Ix3) : ContDiffOn ℝ 2 (actualFillingADMInverseCoefficient g Z i j k) O :=
    (actualFilling_same_ADM_coefficients_smooth_on_true_chart O g Z gC u ZC i j k).of_le (by simp)
  have ρS : ContDiffOn ℝ 2 (fun x=>Real.sqrt (-(g x).det)) O :=
    (((actualMatrix_det_contDiffOn (O:Set SpaceModel) g gC).neg).sqrt
      (fun x hx=>(neg_pos.mpr (gN x hx)).ne')).of_le (by simp)
  let pack := actualFilling_pack_true_first_jet_coefficients_of_smooth_scalar O z r α r₁ α₀ α₁ Sfit
  choose A Ar using fun i j k=>(pack _ (sm i j k)).1
  choose D Dr using fun i j k l=>(pack _ (sm i j k)).2 l
  obtain ⟨⟨v,vr⟩,F⟩ := pack _ ρS
  choose w wr using F
  exact ⟨⟨A,fun l i j k=>D i j k l,v,w⟩,Ar,fun l i j k=>Dr i j k l,vr,wr⟩

theorem actualFilling_Holder_adm_atoms_read_same_parameter_and_axis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Opens SpaceModel) (S : Set SpaceModel) (α : ℝ) (fit : S⊆O)
    (g : SpaceModel→Matrix Ix4 Ix4 ℝ) (Z : SpaceModel→Ix3→ℝ)
    (gC : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (gN : ∀ x∈O,(g x).det<0) (ZC : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) O)
    (A : ActualFillingHolderCoefficientJets S α)
    (R : ActualFillingHolderADMAtomsRead S α g Z A)
    (x : S) (s : ℝ×E) :
    let G := fun y=>actualFillingADMShiftMatrix (g y) (Z y) s.1
    (∀ i j, (actualFillingHolderParameterQuadratic α (A.inv i j 0) (A.inv i j 1) (A.inv i j 2) s).val.1 x=
      ((G x.val)⁻¹) i j) ∧
    (∀ l i j, (actualFillingHolderParameterQuadratic α (A.invAxis l i j 0)
      (A.invAxis l i j 1) (A.invAxis l i j 2) s).val.1 x=
      chartDirectional (endUnitAxis l) (fun y=>((G y)⁻¹) i j) x.val) ∧
    (A.volume.val.1 x=Real.sqrt (-(G x.val).det)) ∧
    ∀ l,(A.volumeAxis l).val.1 x=chartDirectional (endUnitAxis l) (fun y=>Real.sqrt (-(G y).det)) x.val := by
  intro G
  have X : x.val∈O := fit x.property
  have U : ∀ y∈O,(g y).det≠0 := fun y Y=>(gN y Y).ne
  have P (i j : Ix4) := actualFilling_same_ADM_inverse_polynomial_on_true_chart g Z i j s.1 x.val
    (isUnit_iff_ne_zero.mpr (U x.val X))
  have J (l : Ix3) (i j : Ix4) :=
    actualFilling_same_ADM_inverse_actual_chart_axis_polynomial O g Z gC U ZC i j l s.1 x.val X
  have D : (fun y=>Real.sqrt (-(G y).det))=ᶠ[𝓝 x.val] (fun y=>Real.sqrt (-(g y).det)) := by
    filter_upwards [O.isOpen.eventually_mem X] with y Y
    rw [show (G y).det=(g y).det from
      (actualFilling_shift_same_true_density_and_inverse_time_slot (g y) (Z y) s.1
        (isUnit_iff_ne_zero.mpr (U y Y))).1]
  refine ⟨?_,?_,(R.2.2.1 x).trans D.eq_of_nhds.symm,?_⟩
  · intro i j
    rw [actualFilling_Holder_parameter_quadratic_reads_same_coefficients,R.1,R.1,R.1]
    exact (P i j).symm
  · intro l i j
    rw [actualFilling_Holder_parameter_quadratic_reads_same_coefficients,R.2.1,R.2.1,R.2.1]
    exact (J l i j).symm
  · intro l
    unfold chartDirectional
    rw [D.fderiv_eq]
    exact R.2.2.2 l x

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_pack_all_same_adm_Holder_coefficients
#print axioms EMClassification.Tod4.actualFilling_Holder_adm_atoms_read_same_parameter_and_axis
