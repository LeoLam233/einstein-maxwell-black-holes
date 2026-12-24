import C30RSeatEndsTheActualCountedDegenerateHorizonDeterminesASingleRaisedPhysicalEinsteinMaxwellFluxInAllNativeAngularRoomsFromItsOneWeightedDensityR2
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

/-- The counted material angle itself, not a disjoint union of screen
coordinates, carries the physical current. Each receiving chart reads it
through its genuine tangent map throughout the physical Einstein ball. -/
theorem one_actual_degenerate_horizon_and_one_smooth_angular_density_determine_an_intrinsic_flux_vector_on_its_own_label_with_the_correct_reading_through_every_native_tangent_map
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ):
 ∃X:(x:C)→TangentSpace PC x,∀i x:C,x∈(chartAt Y i).source→(chartAt Y i) x∈Metric.ball (chartAt Y i i) (A i).d→
   (mfderiv PC PC (chartAt Y i) x) (X x)=chargedNativeActualFluxVector (A i).A (Γ ∘ (chartAt Y i).symm) ((chartAt Y i) x):=by
 let c:=fun i:C=>chartAt Y i
 let v:=fun i:C=>chargedNativeActualFluxVector (A i).A (Γ ∘ (c i).symm)
 let X:=(fun x:C=>mfderiv PC PC (c x).symm (c x x) (v x (c x x)))
 refine ⟨X,?_⟩
 intro i x src ball
 let e:=c x;let f:=c i;let z:=e x;let P:=chargedGaussianNativeAngularChange x i
 have s:x∈e.source:=mem_chart_source _ _
 have y:e.symm z=x:=e.left_inv s
 have target:z∈e.target:=e.map_source s
 have si:e.symm z∈f.source:=by rw [y];exact src
 have hi:z∈Metric.ball (e x) (A x).d:=Metric.mem_ball_self (A x).positive.2
 have atP:P z=f x:=congrArg (fun a:C=>f a) y
 have hk:P z∈Metric.ball (f i) (A i).d:=by rw [atP];exact ball
 have nat:= (the_actual_charged_flux_and_its_raised_vector_in_two_original_horizon_rooms_are_readings_of_the_same_angular_current A Γ gs x i z hi si hk).2
 change fderiv ℝ P z (v x z)=v i (P z) at nat
 rw [atP] at nat
 have ds:MDifferentiableAt PC PC f (e.symm z):=((contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)).contMDiffAt (f.open_source.mem_nhds si)).mdifferentiableAt (by simp)
 have bs:MDifferentiableAt PC PC e.symm z:=((contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=x)).contMDiffAt (e.open_target.mem_nhds target)).mdifferentiableAt (by simp)
 have fder:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=(f:C→Y)) (f:=(e.symm:Y→C)) z ds bs (v x z)
 rw [mfderiv_eq_fderiv,y] at fder
 exact fder.symm.trans nat
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_actual_degenerate_horizon_and_one_smooth_angular_density_determine_an_intrinsic_flux_vector_on_its_own_label_with_the_correct_reading_through_every_native_tangent_map
