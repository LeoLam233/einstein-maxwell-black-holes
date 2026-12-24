import GEODESIC_ACTUAL_NORMAL_STATION
import DOC_ACTUAL_OPEN_TAIL_TUBE_R2
import DOC_ACTUAL_AF_CLOSED_STATIONARY_TAILS

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput


noncomputable section

variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) {R : ℝ}

def sphereLabel (hR : H.R < R) (a : ActualEndUnitSphere) : H.FarLabel :=
  ⟨R • a.val,lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR a).symm⟩

def tailPoint (x : H.FarLabel) : H.outside := (H.actualTailCut x).val

theorem tailPoint_cont : Continuous H.tailPoint := by
  have hc : Continuous (fun x : H.FarLabel => H.selectedEnd.ι x.val) :=
    H.selectedEnd.smooth.continuousOn.comp_continuous continuous_subtype_val
      (fun x => H.beyond_original_radius.trans x.property)
  have he : Subtype.val ∘ H.tailPoint = fun x => H.selectedEnd.ι x.val := funext H.actualTailCut_val
  exact continuous_induced_rng.mpr (he.symm ▸ hc)

theorem tail_norm_pos (x : H.FarLabel) : 0 < ‖x.val‖ :=
  H.selectedEnd.R₀_pos.trans (H.beyond_original_radius.trans x.property)

def tailDirection (x : H.FarLabel) : ActualEndUnitSphere :=
  ⟨‖x.val‖⁻¹ • x.val,Metric.mem_sphere.mpr (by
    rw [dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (H.tail_norm_pos x).ne'])⟩

theorem tailDirection_cont : Continuous H.tailDirection := by
  have h : Continuous (fun x : H.FarLabel => ‖x.val‖⁻¹) :=
    continuous_subtype_val.norm.inv₀ (fun x => (H.tail_norm_pos x).ne')
  exact (h.smul continuous_subtype_val).subtype_mk _

theorem tailDirection_back (x : H.FarLabel) : ‖x.val‖ • (H.tailDirection x).val = x.val :=
  smul_inv_smul₀ (H.tail_norm_pos x).ne' _

theorem sphereLabel_dir (hR : H.R < R) (a : ActualEndUnitSphere) :
    H.tailDirection (H.sphereLabel hR a) = a := by
  apply Subtype.ext
  change ‖R • a.val‖⁻¹ • R • a.val = a.val
  rw [H.actualSphereRadius_eq hR,inv_smul_smul₀ (H.actualSphereRadius_pos hR).ne']

/-- Radial homotopy in the genuine selected end from the sphere
of radius R to the whole exterior tail. It is constant on that sphere. -/
theorem tail_radial_homotopy (hR : H.R < R) :
    ∃ f : C(unitInterval × H.FarLabel,H.outside),
      (∀ x, f (0,x) = H.actualSphereChart hR (H.tailDirection x)) ∧
      (∀ x, f (1,x) = H.tailPoint x) ∧
      (∀ a t, f (t,H.sphereLabel hR a) = H.actualSphereChart hR a) := by
  let r := fun z : unitInterval × H.FarLabel => (1-z.1.val)*R + z.1.val*‖z.2.val‖
  have hr : Continuous r := by unfold r;fun_prop
  have hb (z : unitInterval × H.FarLabel) : H.R < r z := by
    have h₁ : 0 ≤ z.1.val := z.1.property.1
    have h₂ : z.1.val ≤ 1 := z.1.property.2
    by_cases he : z.1.val = 1
    · simpa only [r,he,sub_self,zero_mul,zero_add,one_mul] using z.2.property
    have h₃ := mul_lt_mul_of_pos_left hR (sub_pos.mpr (lt_of_le_of_ne h₂ he))
    have h₄ := mul_le_mul_of_nonneg_left z.2.property.le h₁
    unfold r
    linarith only [h₃,h₄]
  let g := fun z : unitInterval × H.FarLabel =>
    (⟨r z • (H.tailDirection z.2).val,show H.R < ‖r z • (H.tailDirection z.2).val‖ by
      rw [H.actualSphereRadius_eq (hb z)]
      exact hb z⟩ : H.FarLabel)
  have hg : Continuous g :=
    (hr.smul (continuous_subtype_val.comp (H.tailDirection_cont.comp continuous_snd))).subtype_mk _
  refine ⟨⟨H.tailPoint ∘ g,H.tailPoint_cont.comp hg⟩,?_,?_,?_⟩
  · intro x
    refine congrArg H.tailPoint (show g (0,x) = H.sphereLabel hR (H.tailDirection x) from ?_)
    apply Subtype.ext
    simp [g,r,sphereLabel]
  · intro x
    refine congrArg H.tailPoint (show g (1,x) = x from ?_)
    apply Subtype.ext
    simp [g,r,H.tailDirection_back]
  · intro a t
    refine congrArg H.tailPoint (show g (t,H.sphereLabel hR a) = H.sphereLabel hR a from ?_)
    apply Subtype.ext
    change ((1-t.val)*R + t.val*‖R • a.val‖) • (H.tailDirection (H.sphereLabel hR a)).val = R • a.val
    rw [H.sphereLabel_dir,H.actualSphereRadius_eq hR,show (1-t.val)*R+t.val*R=R by ring]

/-- Each actual lifted sphere extends continuously over the whole
stationary end cut. We lift the preceding radial homotopy; constancy
on the radius-R sphere follows by unique lifting, not by choosing a
new copy independently on each radial line. -/
theorem actualTailLift (hR : H.R < R)
    (L : ActualEndUnitSphere → actualPathClassCover x0)
    (hl : Continuous L) (he : actualPathClassProjection x0 ∘ L = H.actualSphereChart hR) :
    ∃ G : H.FarLabel → actualPathClassCover x0, Continuous G ∧
      (∀ x, actualPathClassProjection x0 (G x) = H.tailPoint x) ∧
      (∀ a, G (H.sphereLabel hR a) = L a) := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  let p := actualPathClassProjection x0
  have hp : IsCoveringMap p := actualPathCoverProjection_isCoveringMap x0
  obtain ⟨f,hf0,hf1,hfR⟩ := H.tail_radial_homotopy hR
  let F : C(H.FarLabel,actualPathClassCover x0) :=
    ⟨L ∘ H.tailDirection,hl.comp H.tailDirection_cont⟩
  have h0 (x : H.FarLabel) : f (0,x) = p (F x) :=
    (hf0 x).trans (congrFun he (H.tailDirection x)).symm
  let D := hp.liftHomotopy f F h0
  have hD (t : unitInterval) (x : H.FarLabel) : p (D (t,x)) = f (t,x) :=
    congrFun (hp.liftHomotopy_lifts f F h0) (t,x)
  refine ⟨fun x => D (1,x),D.continuous.comp (continuous_const.prodMk continuous_id),
    fun x => (hD 1 x).trans (hf1 x),?_⟩
  intro a
  let x := H.sphereLabel hR a
  let q := fun t : unitInterval => D (t,x)
  have hq : Continuous q := D.continuous.comp (continuous_id.prodMk continuous_const)
  have hq0 : q 0 = L a := (hp.liftHomotopy_zero f F h0 x).trans
    (congrArg L (H.sphereLabel_dir hR a))
  have hqP : p ∘ q = p ∘ (fun _ : unitInterval => L a) :=
    funext fun t => (hD t x).trans ((hfR a t).trans (congrFun he a).symm)
  exact congrFun (hp.eq_of_comp_eq hq continuous_const hqP 0 hq0) 1

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.tailPoint_cont
#print axioms EMClassification.ClassificationInput.tailDirection_cont
#print axioms EMClassification.ClassificationInput.tailDirection_back
#print axioms EMClassification.ClassificationInput.sphereLabel_dir
#print axioms EMClassification.ClassificationInput.tail_radial_homotopy
#print axioms EMClassification.ClassificationInput.actualTailLift
