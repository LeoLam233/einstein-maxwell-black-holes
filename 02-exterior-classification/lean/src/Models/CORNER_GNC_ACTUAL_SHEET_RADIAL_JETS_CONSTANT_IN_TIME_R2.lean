import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_PERIODIC_ALL_RADIAL_JETS_R2
import TOD2_CORNER_GNC_ACTUAL_SHEET_TANGENTIAL_CONNEXITY_R6

/-! Every actual radial coefficient on the physical null sheet
is independent of its original Gaussian time, not merely equal
at integral multiples of the period. -/
namespace EMClassification.WedgeEdge
open Set Filter
open EMClassification.Tod3.StationaryRicci
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_time_flat_next_order_makes_same_sheet_radial_word_constant
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (allTime:∀x∈O,∀t:ℝ,x+t • eAxis 0∈O) (n:ℕ)
    (Q:gncActualTimeFlatOrder O (n+1) f)
    (x:SpaceTimeModel) (X:x∈O) (R:axisRead 1 x=0) (t:ℝ) :
    gncActualRealRadialWord n f (x+t • eAxis 0)=gncActualRealRadialWord n f x := by
  let h:=gncActualRealRadialWord n f
  let w:=fun s:ℝ=>x+s • eAxis 0
  let u:=fun s:ℝ=>h (w s)
  have nS : ContDiffOn ℝ ∞ h O:=gnc_actual_radial_word_smoothOn f O o Q.1 n
  have R' (s:ℝ) : axisRead 1 (w s)=0 := by
    have Z : axisRead 1 (eAxis 0)=0 := by simp [axisRead,eAxis]
    unfold w
    rw [map_add,map_smul,Z,smul_zero,add_zero,R]
  have DV (s:ℝ) : chartPartial h (w s) 0=0 := by
    have E := gnc_actual_radial_word_commutes_with_coordinate_derivative f O o Q.1 n 0
    exact (show chartPartial h (w s) 0=gncActualRealRadialWord n (gncActualTimePartial f) (w s)
      from E (allTime x X s)).trans (Q.2 (w s) (allTime x X s) (R' s) n (Nat.lt_succ_self n))
  have DH (s:ℝ) : HasDerivAt u 0 s := by
    have K := ((nS (w s) (allTime x X s)).contDiffAt (o.mem_nhds (allTime x X s))).differentiableAt (by simp)
    have B : HasDerivAt w (eAxis 0) s := gnc_tangent_affine_derivative x 0 s
    have E := K.hasFDerivAt.comp_hasDerivAt s B
    change HasDerivAt u (chartPartial h (w s) 0) s at E
    rwa [DV s] at E
  have D0 (s:ℝ) : fderiv ℝ u s=0 := by simpa using (DH s).hasFDerivAt.fderiv
  have V := Convex.norm_image_sub_le_of_norm_fderiv_le (f:=u)
    (fun s _=>(DH s).differentiableAt) (fun s _=>by rw [D0,norm_zero])
    (convex_univ : Convex ℝ (Set.univ:Set ℝ)) (mem_univ (0:ℝ)) (mem_univ t)
  have E : u t=u 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by simpa only [zero_mul] using V) (norm_nonneg _)))
  simpa [u,w,h] using E

theorem gnc_actual_all_flat_orders_make_every_same_sheet_radial_word_constant
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (allTime:∀x∈O,∀t:ℝ,x+t • eAxis 0∈O)
    (Q:∀n:ℕ,gncActualTimeFlatOrder O n f)
    (x:SpaceTimeModel) (X:x∈O) (R:axisRead 1 x=0) (t:ℝ) (n:ℕ) :
    gncActualRealRadialWord n f (x+t • eAxis 0)=gncActualRealRadialWord n f x :=
  gnc_actual_time_flat_next_order_makes_same_sheet_radial_word_constant O o f allTime n (Q (n+1)) x X R t

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_time_flat_next_order_makes_same_sheet_radial_word_constant
#print axioms EMClassification.WedgeEdge.gnc_actual_all_flat_orders_make_every_same_sheet_radial_word_constant

