import C30RSeatEndsTheSameOriginalOrdinaryGaussianSectorPaysEveryPhysicalMatrixAndFaradayTimeJetNeededByTheThreeStationaryPotentialsWithoutAnUnpaidKomarOrMaxwellFlatnessAssumptionR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem the_positive_interior_of_one_actual_original_angular_gaussian_disk_is_connected_and_approaches_every_point_of_the_entire_original_zero_radius_sheet
 (r a:ℝ)(rp:0<r)(ap:0<a)(b:ℝ×ℝ):
 let K:=actualSingleNullCollarRead;let B:=Metric.ball b a
 let W:=K ⁻¹' (Ioo (-r) r×ˢ((univ:Set ℝ)×ˢB));let U:=K ⁻¹' (Ioo (0:ℝ) r×ˢ((univ:Set ℝ)×ˢB))
 IsOpen W ∧ IsOpen U ∧ U⊆W ∧ IsPreconnected U ∧ U.Nonempty ∧
 (∀z∈W,axisRead 1 z=0→z∈closure U) ∧
 (∀z∈W,∀t:ℝ,z+t • eAxis 0∈W) ∧
 ∀z:E,∀t:ℝ,K (z+t • eAxis 0)=((K z).1,(K z).2.1+t,(K z).2.2):=by
 intro K B W U
 have bo:IsOpen B:=Metric.isOpen_ball
 have wo:IsOpen W:=(isOpen_Ioo.prod (isOpen_univ.prod bo)).preimage K.continuous
 have uo:IsOpen U:=(isOpen_Ioo.prod (isOpen_univ.prod bo)).preimage K.continuous
 have su:U⊆W:=fun z hz=>⟨⟨(neg_lt_zero.mpr rp).trans hz.1.1,hz.1.2⟩,hz.2⟩
 have cv:Convex ℝ (Ioo (0:ℝ) r×ˢ((univ:Set ℝ)×ˢB)):=(convex_Ioo _ _).prod (convex_univ.prod (convex_ball b a))
 have cu:IsPreconnected U:=(cv.linear_preimage K.toLinearMap).isPreconnected
 obtain ⟨ax,_,_,_⟩:=the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart r rp ((univ:Set ℝ)×ˢB) (isOpen_univ.prod bo)
 have kt(z:E)(t:ℝ):K (z+t • eAxis 0)=((K z).1,(K z).2.1+t,(K z).2.2):=by
   rw [map_add,map_smul,ax];ext <;> simp [smul_eq_mul]
 have kr(z:E)(t:ℝ):K (z+t • eAxis 1)=((K z).1+t,(K z).2):=by
   rw [map_add,map_smul,ax];ext <;> simp [smul_eq_mul]
 have base:U.Nonempty:=by
   refine ⟨(r/2) • eAxis 1 + b.1 • eAxis 2 + b.2 • eAxis 3,?_⟩
   have reader:K ((r/2) • eAxis 1+b.1 • eAxis 2+b.2 • eAxis 3)=(r/2,(0:ℝ),b):=by
     ext <;> simp [K,actualSingleNullCollarRead,axisRead,eAxis]
   change K ((r/2) • eAxis 1+b.1 • eAxis 2+b.2 • eAxis 3)∈Ioo (0:ℝ) r×ˢ((univ:Set ℝ)×ˢB);rw [reader]
   exact ⟨⟨half_pos rp,half_lt_self rp⟩,mem_univ _,Metric.mem_ball_self ap⟩
 refine ⟨wo,uo,su,cu,base,?_,?_,kt⟩
 · intro z hz zero
   have zr:(K z).1=0:=zero
   let line:=fun t:ℝ=>z+t • eAxis 1
   have cont:Continuous line:=by dsimp [line];fun_prop
   have live:line '' Ioo (0:ℝ) r ⊆U:=by
     rintro _ ⟨t,ht,rfl⟩
     change K (z+t • eAxis 1)∈Ioo (0:ℝ) r×ˢ((univ:Set ℝ)×ˢB)
     rw [kr,zr,zero_add];exact ⟨ht,hz.2⟩
   have orig:(0:ℝ)∈closure (Ioo (0:ℝ) r):=by rw [closure_Ioo rp.ne];exact ⟨le_rfl,rp.le⟩
   have h:=closure_mono live (mem_closure_image cont.continuousAt orig)
   simpa only [line,zero_smul,add_zero] using h
 · intro z hz t;change K (z+t • eAxis 0)∈Ioo (-r) r×ˢ((univ:Set ℝ)×ˢB)
   rw [kt];exact ⟨hz.1,mem_univ _,hz.2.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_interior_of_one_actual_original_angular_gaussian_disk_is_connected_and_approaches_every_point_of_the_entire_original_zero_radius_sheet
