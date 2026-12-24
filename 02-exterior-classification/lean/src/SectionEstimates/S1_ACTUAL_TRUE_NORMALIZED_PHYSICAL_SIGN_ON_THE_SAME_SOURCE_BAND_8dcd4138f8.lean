import TOD4_TOD5_S1_ACTUAL_NORMALIZED_BRANCH_RADIAL_MEAN_KEEPS_GROWTH_AND_TRUE_SIGNS
import TOD4_TOD5_S1_ACTUAL_COMPACT_SOURCE_SIGN_MARKERS_RETAIN_THEIR_OWN_BRANCH_UNDER_THE_TRUE_EXP

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A signed value on the actual source buffer passes to the same
normalized physical radial mean. Only the active auxiliary tangent
vectors occur. Outside the true IVP domain the Borel representative
can be zero, and no other label is ever used by that read. -/
theorem ClassificationInput.actualS1_same_average_retains_the_uniform_gap_on_its_true_source_buffer
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M)
    (p : M) (R : ActualS1AuxiliaryBorelRoom H V O p)
    (E : OpenPartialHomeomorph X M) (Q F : Set X) (EQ : E.source⊆Q)
    (h : Q→ℝ) (a : M→ℝ) (aS : LowerSemicontinuous a)
    (D : ℝ) (D0 : 0≤D) (aB : ∀ y,0≤a y∧a y≤D)
    (read : ∀ y : E.target,a y.val=h ⟨E.symm y.val,EQ (E.map_target y.property)⟩)
    (L U : ℝ) (sign : ∀ x : Q,x.val∈F→L≤h x ∧ h x≤U)
    (z : SpaceTimeModel) (ψ : ℝ→ℝ) (ψ0 : ∀ t,0≤ψ t) :
    let e := extChartAt STModel p
    let ρ := fun u=>actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V p) ψ (z,u)
    Integrable ρ volume→0<∫ u,ρ u →
    (∀ u,0<ρ u→(z,u)∈R.A.domain ∧
      let y := e.symm (R.A.exp (z,u))
      y∈E.target∧E.symm y∈F) →
    L≤R.average ψ a z/R.mass ψ z ∧ R.average ψ a z/R.mass ψ z≤U := by
  classical
  intro e ρ Iρ m0 supp
  let A : Set SpaceTimeModel := {u | (z,u)∈R.A.domain}
  have C : Continuous (fun u : SpaceTimeModel=>(z,u)) := continuous_const.prodMk continuous_id
  have Ao : IsOpen A := R.A.domain_open.preimage C
  let b (u : A) := a (e.symm (R.A.exp (z,u.val)))
  let f := actualS1ValueZeroOff A b
  have Ec : ContinuousOn (fun u : SpaceTimeModel=>R.A.exp (z,u)) A :=
    (show ContinuousOn R.A.exp R.A.domain from
      fun x X=>(R.A.joint_regular X).snd.continuousAt.continuousWithinAt).comp C.continuousOn (fun _ A=>A)
  have T : MapsTo (fun u : SpaceTimeModel=>R.A.exp (z,u)) A e.target :=
    fun u U=>(R.exp_of_true_domain_in_original_tube U).1
  have bc : Continuous (fun u : A=>e.symm (R.A.exp (z,u.val))) :=
    continuousOn_iff_continuous_domRestrict.mp ((continuousOn_extChartAt_symm p).comp Ec T)
  have bS : LowerSemicontinuous b := fun u t U=>bc.continuousAt.tendsto.eventually (aS _ _ U)
  have fM : Measurable f :=
    (actualS1_same_nonnegative_path_value_zero_extension_is_lsc A Ao b bS (fun u=>(aB _).1)).measurable
  have vb (u : SpaceTimeModel) : 0≤f u∧f u≤D := by
    by_cases U : u∈A
    · simpa only [f,actualS1ValueZeroOff,dite_eq_left U,b] using aB (e.symm (R.A.exp (z,u)))
    · simpa only [f,actualS1ValueZeroOff,dite_eq_right U] using And.intro (le_rfl : (0:ℝ)≤0) D0
  have ρ0 (u : SpaceTimeModel) : 0≤ρ u := mul_nonneg (Real.sqrt_nonneg _) (ψ0 _)
  have I : Integrable (fun u=>ρ u*f u) volume := by
    refine (Iρ.mul_const D).mono' (Iρ.aestronglyMeasurable.mul fM.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ρ0 u) (vb u).1)]
    exact mul_le_mul_of_nonneg_left (vb u).2 (ρ0 u)
  have fR (u : SpaceTimeModel) (u0 : 0<ρ u) : f u=a (e.symm (R.A.exp (z,u))) := by
    have T : u∈A := (supp u u0).1
    simp only [f,actualS1ValueZeroOff,dite_eq_left T,b]
  have s : ∀ᵐ u ∂(volume : Measure SpaceTimeModel),0<ρ u→L≤f u∧f u≤U := by
    filter_upwards with u
    intro u0
    let y := e.symm (R.A.exp (z,u))
    have Y : y∈E.target := (supp u u0).2.1
    rw [fR u u0,show a (e.symm (R.A.exp (z,u)))=a (⟨y,Y⟩ : E.target).val from rfl,
      read ⟨y,Y⟩]
    exact sign _ (supp u u0).2.2
  have J := actualS1_same_normalized_branch_mean_preserves_every_active_value_lower_upper_bound
    volume ρ f Iρ ρ0 m0 I L U s
  have E' : R.average ψ a z=∫ u,ρ u*f u := by
    apply integral_congr_ae
    filter_upwards with u
    change ρ u*a (e.symm (R.A.exp (z,u)))=ρ u*f u
    by_cases U : 0<ρ u
    · rw [fR u U]
    · rw [le_antisymm (le_of_not_gt U) (ρ0 u),zero_mul,zero_mul]
  rw [E']
  exact J

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_average_retains_the_uniform_gap_on_its_true_source_buffer
