import C30RLead14StationaryReturnWindowR2
import TOD4_GRAPH_ACTUAL_TILTED_MOVING_INVERSE_FIRST_JET_R2

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 0 in
/-- Smoothness of the **chosen** true stationary inverse. The ordinary
inverse-function theorem may use a different local witness, but it
agrees with the actual inverse on a genuine common germ. -/
theorem c30rLead14_same_stationary_inverse_is_smooth_in_its_physical_window
    (I : OpenPartialHomeomorph SpaceModel SpaceModel)
    (F : SpaceModel → SpaceModel) (eq : ∀ x∈I.source,I x=F x)
    (C : ∀ x∈I.source,ContDiffAt ℝ ∞ F x)
    (D : ∀ x∈I.source,∃ J : SpaceModel ≃L[ℝ] SpaceModel,
      HasFDerivAt F J.toContinuousLinearMap x) :
    ContDiffOn ℝ ∞ I.symm I.target := by
  intro y Y
  let x := I.symm y
  have X : x∈I.source := I.map_target Y
  have read : F x=y := (eq x X).symm.trans (I.right_inv Y)
  obtain ⟨J,JD⟩ := D x X
  let I₁ := (C x X).toOpenPartialHomeomorph F JD (by simp)
  have X₁ : x∈I₁.source := (C x X).mem_toOpenPartialHomeomorph_source JD (by simp)
  have readX : F x∈I₁.target := (C x X).image_mem_toOpenPartialHomeomorph_target JD (by simp)
  have H : ContDiffAt ℝ ∞ I₁.symm y := read ▸ (C x X).to_localInverse JD (by simp)
  have same : I.symm =ᶠ[𝓝 y] I₁.symm := by
    have IC : ContinuousAt I.symm y := I.continuousOn_symm.continuousAt (I.open_target.mem_nhds Y)
    filter_upwards [I.open_target.eventually_mem Y,IC.eventually (I₁.open_source.eventually_mem X₁)] with z Z R
    have R' : I₁ (I.symm z)=z := (eq _ (I.map_target Z)).symm.trans (I.right_inv Z)
    exact (I₁.left_inv R).symm.trans (congrArg I₁.symm R')
  exact (H.congr_of_eventuallyEq same).contDiffWithinAt

set_option maxHeartbeats 0 in
/-- Return the actual approximating heights and actual signed lapses to
one fixed original stationary neighborhood. Their values are not taken
on a new representation: the original graph is re-read through its
own inverse at every late index. -/
theorem c30rLead14_original_height_and_lapse_return_through_their_same_moving_inverses
    (U V : Set SpaceModel) (UO : IsOpen U)
    (I : OpenPartialHomeomorph SpaceModel SpaceModel)
    (F : ℕ → SpaceModel → SpaceModel) (P : SpaceModel → SpaceModel)
    (readI : ∀ y∈I.source,I y=P y) (origU : I.source⊆U) (VT : V⊆I.target)
    (K : ℝ) (returns : ∀ᶠ n in atTop,∃ I' : OpenPartialHomeomorph SpaceModel SpaceModel,
      I'.source=I.source ∧ (∀ z∈I'.source,I' z=F n z) ∧ V⊆I'.target ∧
      ∀ y∈V,dist (I'.symm y) (I.symm y)≤K*dist y (F n (I.symm y)))
    (proj : ∀ y∈U,Tendsto (fun n=>F n y) atTop (𝓝 (P y)))
    (u l : ℕ → SpaceModel → ℝ) (w L : SpaceModel → ℝ) (h : ℝ)
    (uOld lOld : ℕ → SpaceModel → ℝ)
    (old : ∀ᶠ n in atTop,∀ z∈U,
      uOld n (F n z)=h+u n z ∧ lOld n (F n z)=l n z)
    (moving : ∀ z∈U,∀ a : ℕ→SpaceModel,Tendsto a atTop (𝓝 z) →
      Tendsto (fun n=>u n (a n)) atTop (𝓝 (w z)) ∧
        Tendsto (fun n=>l n (a n)) atTop (𝓝 (L z))) :
    ∀ y∈V,Tendsto (fun n => (uOld n y,lOld n y)) atTop (𝓝 (h+w (I.symm y),L (I.symm y))) := by
  classical
  intro y Y
  let x := I.symm y
  have XS : x∈I.source := I.map_target (VT Y)
  have X : x∈U := origU XS
  have hit : P x=y := (readI x XS).symm.trans (I.right_inv (VT Y))
  let Good (n : ℕ) (I' : OpenPartialHomeomorph SpaceModel SpaceModel) := I'.source=I.source ∧
    (∀ z∈I'.source,I' z=F n z) ∧ V⊆I'.target ∧
    ∀ b∈V,dist (I'.symm b) (I.symm b)≤K*dist b (F n (I.symm b))
  let J (n : ℕ) : OpenPartialHomeomorph SpaceModel SpaceModel :=
    if E : ∃ I',Good n I' then E.choose else I
  have JG : ∀ᶠ n in atTop, Good n (J n) := by
    filter_upwards [returns] with n N
    change ∃ I',Good n I' at N
    simp only [J,dif_pos N]
    exact N.choose_spec
  let a := fun n=>(J n).symm y
  have F0 : Tendsto (fun n=>F n x) atTop (𝓝 y) := hit ▸ proj x X
  have d0 : Tendsto (fun n=>K*dist y (F n x)) atTop (𝓝 0) := by
    simpa only [dist_self,mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y)).dist F0).const_mul K
  have aL : Tendsto a atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
      (JG.mono (fun n H => H.2.2.2 y Y)) d0
  have law : ∀ᶠ n in atTop, uOld n y=h+u n (a n) ∧ lOld n y=l n (a n) := by
    filter_upwards [old,JG] with n N Q
    have M : a n ∈ (J n).source := (J n).map_target (Q.2.2.1 Y)
    have Fhit : F n (a n)=y := (Q.2.1 (a n) M).symm.trans ((J n).right_inv (Q.2.2.1 Y))
    have N' := N (a n) (origU (Q.1 ▸ M))
    simpa only [Fhit] using N'
  have both := moving x X a aL
  exact (((tendsto_const_nhds : Tendsto (fun _ : ℕ=>h) atTop (𝓝 h)).add both.1).prodMk_nhds both.2).congr'
    (law.mono (fun n H=>Prod.ext H.1.symm H.2.symm))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_same_stationary_inverse_is_smooth_in_its_physical_window
#print axioms EMClassification.Tod4.c30rLead14_original_height_and_lapse_return_through_their_same_moving_inverses
