import C30RSeatSpin.OriginalPhysicalTrueStereographicCircleCalculatesItsOwnGenuineModTwoFirstGenerator
import C30RSeatSpin.OriginalPhysicalFirstSingularPrismUsesItsTwoActualOrderedTriangles
import C30RSeatSpin.OriginalPhysicalCutSpheresEraseTheActualSingularSpinObstructionOnceTheirOwnRelativeGroupVanishes

/-! The actual punctured stereographic plane retains the one genuine
first singular generator of the real unit circle. The polar map
reads the untranslated physical direction from the same removed
point; homotopy only contracts the true positive radial factor. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity Metric EMClassification.Tod3.SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem physicalFirstClassIdPush (z : NativeChain X 1) :
    nativeChainPush (ContinuousMap.id X) 1 z=z := by
  have t : nativeChainPush (ContinuousMap.id X) 1=LinearMap.id := by
    apply Finsupp.lhom_ext
    intro s r
    have repr : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul]
    simp only [nativeChainPush_on_generator,ContinuousMap.id_comp,LinearMap.id_apply]
  rw [t,LinearMap.id_apply]

private theorem physicalDoubleFirstChain (z : NativeChain X 1) : z+z=0 := by
  ext s
  change z s+z s=0
  exact (show ∀r : ZMod 2,r+r=0 by decide) _

theorem a_genuine_homotopy_equivalence_transports_one_original_nonzero_first_cycle_and_its_exact_spanning_law
    (h : ContinuousMap.HomotopyEquiv X Y) (R : OriginalFirstCycleGenerator X) :
    Nonempty (OriginalFirstCycleGenerator Y) := by
  let C := nativeChainPush h.toFun 1 R.cycle
  have closed : nativeDel1 Y C=0 := by
    dsimp only [C]
    rw [original_true_one_boundary_pays_its_same_actual_two_endpoint_push,R.closed,map_zero]
  refine ⟨⟨C,closed,?_,?_⟩⟩
  · rintro ⟨w,hw⟩
    obtain ⟨H⟩:=h.left_inv
    have row := the_genuine_original_degree_one_prism_compares_its_two_actual_endpoint_pushes H R.cycle
    rw [R.closed,map_zero,add_zero,physicalFirstClassIdPush,
      actual_native_singular_chain_push_preserves_the_identical_continuous_composition,
      LinearMap.comp_apply] at row
    have g := nativeDel2_push h.invFun w
    rw [hw] at g
    have central : nativeDel2 X (originalActualOneChainPrism H R.cycle)=nativeDel2 X (nativeChainPush h.invFun 2 w)+R.cycle :=
      row.trans (congrArg (fun z : NativeChain X 1=>z+R.cycle) g.symm)
    refine R.nonzero ⟨originalActualOneChainPrism H R.cycle+nativeChainPush h.invFun 2 w,?_⟩
    rw [map_add,central]
    calc
      _=((nativeDel2 X (nativeChainPush h.invFun 2 w))+
           (nativeDel2 X (nativeChainPush h.invFun 2 w)))+R.cycle := by ac_rfl
      _=_ := by rw [physicalDoubleFirstChain,zero_add]
  · intro z hz
    let v := nativeChainPush h.invFun 1 z
    have dv : nativeDel1 X v=0 := by
      dsimp only [v]
      rw [original_true_one_boundary_pays_its_same_actual_two_endpoint_push,hz,map_zero]
    obtain ⟨a,w,hw⟩:=R.spans v dv
    obtain ⟨H⟩:=h.right_inv
    have row := the_genuine_original_degree_one_prism_compares_its_two_actual_endpoint_pushes H z
    rw [hz,map_zero,add_zero,physicalFirstClassIdPush,
      actual_native_singular_chain_push_preserves_the_identical_continuous_composition,LinearMap.comp_apply] at row
    change nativeDel2 Y (originalActualOneChainPrism H z)=nativeChainPush h.toFun 1 v+z at row
    rw [hw,map_add,map_smul,←nativeDel2_push] at row
    change nativeDel2 Y (originalActualOneChainPrism H z)=a • C+nativeDel2 Y (nativeChainPush h.toFun 2 w)+z at row
    refine ⟨a,nativeChainPush h.toFun 2 w+originalActualOneChainPrism H z,?_⟩
    rw [map_add,row]
    symm
    calc
      _=(a • C+a • C)+(nativeDel2 Y (nativeChainPush h.toFun 2 w)+nativeDel2 Y (nativeChainPush h.toFun 2 w))+z := by ac_rfl
      _=_ := by simp only [physicalDoubleFirstChain,zero_add]

abbrev OriginalPhysicalPuncturedPlane (m : OriginalPhysicalCirclePlane) :=
  ({m}ᶜ : Set OriginalPhysicalCirclePlane)

private theorem puncturePhysicalDirectionNeverZero
    {m : OriginalPhysicalCirclePlane} (x : OriginalPhysicalPuncturedPlane m) :
    x.val-m≠0 := sub_ne_zero.mpr x.property

private theorem originalPhysicalCircleUnit (x : OriginalPhysicalUnitCircle) : ‖x.val‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using x.property

def originalPhysicalPuncturedPlanePolar (m : OriginalPhysicalCirclePlane) :
    OriginalPhysicalPuncturedPlane m ≃ₜ OriginalPhysicalUnitCircle×Set.Ioi (0:ℝ) where
  toFun x :=
    let a := x.val-m
    let h : 0<‖a‖ := norm_pos_iff.mpr (puncturePhysicalDirectionNeverZero x)
    (⟨‖a‖⁻¹ • a,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']⟩,
      ⟨‖a‖,h⟩)
  invFun w := ⟨m+w.2.val • w.1.val,by
    have n : ‖w.2.val • w.1.val‖=w.2.val := by
      rw [norm_smul,Real.norm_of_nonneg w.2.property.le,originalPhysicalCircleUnit,mul_one]
    change m+w.2.val • w.1.val≠m
    intro eq
    have z : w.2.val • w.1.val=0 := add_left_cancel (eq.trans (add_zero m).symm)
    rw [z,norm_zero] at n
    exact w.2.property.ne n⟩
  left_inv x := by
    apply Subtype.ext
    change m+‖x.val-m‖ • (‖x.val-m‖⁻¹ • (x.val-m))=x.val
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (puncturePhysicalDirectionNeverZero x)),one_smul]
    abel
  right_inv w := by
    have n : ‖w.2.val • w.1.val‖=w.2.val := by
      rw [norm_smul,Real.norm_of_nonneg w.2.property.le,originalPhysicalCircleUnit,mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change ‖m+w.2.val • w.1.val-m‖⁻¹ • (m+w.2.val • w.1.val-m)=w.1.val
      rw [add_sub_cancel_left,n,smul_smul,inv_mul_cancel₀ w.2.property.ne',one_smul]
    · apply Subtype.ext
      change ‖m+w.2.val • w.1.val-m‖=w.2.val
      rw [add_sub_cancel_left,n]
  continuous_toFun := by
    have cv : Continuous (fun x : OriginalPhysicalPuncturedPlane m=>x.val-m):=continuous_subtype_val.sub continuous_const
    apply Continuous.prodMk
    · exact ((cv.norm.inv₀ (fun x=>norm_ne_zero_iff.mpr (puncturePhysicalDirectionNeverZero x))).smul cv).subtype_mk _
    · exact cv.norm.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst))

theorem the_original_punctured_euclidean_plane_has_the_same_single_genuine_mod_two_first_generator_as_its_unit_circle
    (m : OriginalPhysicalCirclePlane) (p : OriginalPhysicalUnitCircle) :
    Nonempty (OriginalFirstCycleGenerator (OriginalPhysicalPuncturedPlane m)) := by
  let U := Set.Ioi (0:ℝ)
  letI : ContractibleSpace U := (convex_Ioi (0:ℝ)).contractibleSpace ⟨1,mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1)⟩
  obtain ⟨H⟩:=ContractibleSpace.hequiv U Unit
  let E := ((ContinuousMap.HomotopyEquiv.refl OriginalPhysicalUnitCircle).prodCongr H).trans
    (Homeomorph.prodUnique OriginalPhysicalUnitCircle Unit).toHomotopyEquiv
  let F := (originalPhysicalPuncturedPlanePolar m).toHomotopyEquiv.trans E
  obtain ⟨r⟩:=the_true_native_unit_circle_has_one_genuine_nonzero_first_cycle_spanning_all_mod_two_first_classes p
  exact a_genuine_homotopy_equivalence_transports_one_original_nonzero_first_cycle_and_its_exact_spanning_law F.symm r

#print axioms a_genuine_homotopy_equivalence_transports_one_original_nonzero_first_cycle_and_its_exact_spanning_law
#print axioms the_original_punctured_euclidean_plane_has_the_same_single_genuine_mod_two_first_generator_as_its_unit_circle
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
