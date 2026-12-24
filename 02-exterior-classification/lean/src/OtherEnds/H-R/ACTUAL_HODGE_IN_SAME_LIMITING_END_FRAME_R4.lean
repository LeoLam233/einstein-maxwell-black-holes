import TOD4_ACTUAL_ORIENTATION_R6
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import TOD6_OTHER_END_ACTUAL_SAME_NATIVE_AF_PAIR_LIMIT_R2
open Set Filter Function
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The same actual Hodge operator passes to the limiting end frame
by its signed metric volume and its original inverse metric slots. -/
theorem other_end_actual_oriented_hodge_tends_in_same_end_frame
    {X : Type*} (l : Filter X) (g F : X → FourMatrix) (gstar Fstar : FourMatrix) (s : ℝ)
    (hG : ∀ i j, Tendsto (fun x => g x i j) l (𝓝 (gstar i j)))
    (hI : ∀ i j, Tendsto (fun x => (g x)⁻¹ i j) l (𝓝 (gstar⁻¹ i j)))
    (hF : ∀ i j, Tendsto (fun x => F x i j) l (𝓝 (Fstar i j))) :
    ∀ i j, Tendsto (fun x => physicalPointDual (g x) (F x) s i j) l
      (𝓝 (physicalPointDual gstar Fstar s i j)) := by
  have hgm : Tendsto g l (𝓝 gstar) := tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hG i))
  have hDet : Continuous (Matrix.det : FourMatrix → ℝ) := by
    change Continuous (fun a : FourMatrix => a.det)
    simp only [Matrix.det_apply']
    fun_prop
  have hd : Tendsto (fun x => (g x).det) l (𝓝 gstar.det) :=
    hDet.continuousAt.tendsto.comp hgm
  have hVol := (((Real.continuous_sqrt.continuousAt.tendsto.comp hd.neg).const_mul s).div_const 2)
  have hA (i j : Ix4) : Tendsto (fun x => ((g x)⁻¹ * F x) i j) l (𝓝 ((gstar⁻¹ * Fstar) i j)) := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ (fun k _ => (hI i k).mul (hF k j))
  have hU (i j : Ix4) : Tendsto (fun x => ((g x)⁻¹ * F x * (g x)⁻¹.transpose) i j) l
      (𝓝 ((gstar⁻¹ * Fstar * gstar⁻¹.transpose) i j)) := by
    change Tendsto (fun x => ∑ k, ((g x)⁻¹ * F x) i k * (g x)⁻¹ j k) l
      (𝓝 (∑ k, (gstar⁻¹ * Fstar) i k * gstar⁻¹ j k))
    exact tendsto_finsetSum _ (fun k _ => (hA i k).mul (hI j k))
  intro i j
  unfold physicalPointDual signedHodgeMatrix
  exact hVol.mul (tendsto_finsetSum _ (fun a _ =>
    tendsto_finsetSum _ (fun b _ => (hU a b).const_mul (leviCivita i j a b))))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_oriented_hodge_tends_in_same_end_frame
