import TOD4_GRAPH_FACE_ACTUAL_SMOOTH_SYMMETRIC_SHRINK_R2
import C30RSeatEndsARegularPhysicalReturnOnlyOnThePositiveWedgeAlreadyFixesEveryTrueBalancedCoframeWordAndItsOwnFirstNormalJetAtTheMissingAngularMarkR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix TopologicalSpace Tod4 WedgeEdge Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
private theorem coincidentAtBoundary {M : Type*} [TopologicalSpace M] {S : Type*} [TopologicalSpace S] [T2Space S]
    (U O : Set M) (Oo : IsOpen O) (p : M) (pU : p∈closure U) (pO : p∈O)
    (f g : M→S) (fc : ContinuousOn f O) (gc : ContinuousOn g O) (same : EqOn f g (U∩O)) :
    f p=g p := by
  let l := 𝓝[U] p
  let _ : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp pU
  have hO : ∀ᶠ x in l,x∈O := (nhdsWithin_le_nhds : l≤𝓝 p) (Oo.eventually_mem pO)
  have hU : ∀ᶠ x in l,x∈U := self_mem_nhdsWithin
  have E : f=ᶠ[l]g := (hU.and hO).mono (fun _ h=>same h)
  have ft : Tendsto f l (𝓝 (f p)) := (fc.continuousAt (Oo.mem_nhds pO)).tendsto.mono_left nhdsWithin_le_nhds
  have gt : Tendsto g l (𝓝 (g p)) := (gc.continuousAt (Oo.mem_nhds pO)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (ft.congr' E) gt

private theorem incidentWords
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι→E) (I : List ι) (U : Set E) (uo : IsOpen U) (O : Opens E)
    (p : E) (hp : p∈O) (hu : p∈closure U)
    (f g : E→ℝ) (fs : ContDiffOn ℝ ∞ f O) (gs : ContDiffOn ℝ ∞ g O)
    (e : EqOn f g (U∩(O:Set E))) :
    actualFaceAxisWord a I f p=actualFaceAxisWord a I g p := by
  apply coincidentAtBoundary
    U (O:Set E) O.isOpen p hu hp _ _
    (actualFace_actualAxisWord_is_smooth a I O f fs).continuousOn
    (actualFace_actualAxisWord_is_smooth a I O g gs).continuousOn
  intro x hx
  exact (actualFace_axisWord_germ_congr a I (((uo.inter O.isOpen).eventually_mem hx).mono
    (fun _ hy=>e hy))).self_of_nhds

local notation "E" => SpaceTimeModel
theorem the_original_signed_field_minus_its_true_two_normal_pullback_has_every_genuine_spacetime_derivative_zero_on_the_same_corner_of_that_reflected_room (G B:Cov2)(O:Opens E)(rev:MapsTo actualFaceReflectLinear O O)
 (g:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)(b:∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) O)
 (sym:actualGraphFaceMetricPull B=B)(pos:∀z∈O,0≤z 0→0≤z 1→B z=G z)
 (x:E)(xo:x∈O)(zero:actualGraphNormalRadius x=0)(i j:Ix4)(I:List Ix4):
 actualFaceAxisWord actualFaceAmbientAxis I (fun z=>G z i j-actualGraphFaceMetricPull G z i j) x=0:=by
 let J:=actualFaceReflectLinear
 have fixed:J x=x:=actualFaceReflectLinear_fixes_axis x zero
 have zaxis(k:Ix4)(sk:actualGraphFaceMetricSign k=(-1:ℝ)):x k=0:=by
   have rr:=congrArg (fun w:E=>w k) fixed
   change actualFaceReflectLinear x k=x k at rr
   rw [actualFaceReflectLinear_slot,sk] at rr;linarith
 let R:= (O:Set E)∩{z:E|0<z 0 ∧ 0<z 1}
 have ro:IsOpen R:=O.isOpen.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have accum:x∈closure R:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room O O.isOpen x xo (zaxis 0 rfl).ge (zaxis 1 rfl).ge
 have orig:=incidentWords actualFaceAmbientAxis I R ro O x xo accum (fun z=>G z i j) (fun z=>B z i j) (g i j) (b i j) (fun z hz=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) (pos z hz.2 hz.1.2.1.le hz.1.2.2.le).symm)
 let c:=actualGraphFaceMetricSign i*actualGraphFaceMetricSign j
 let h:=(I.map actualGraphFaceMetricSign).prod
 have read(F:Cov2):(fun z=>actualGraphFaceMetricPull F z i j)=(fun z=>c*F (J z) i j):=by
   funext z; rw [show J z=actualGraphSpacetimeFaceReflect z from actualFaceReflectLinear_reads_same z];rfl
 have scale(F:Cov2)(sm:ContDiffOn ℝ ∞ (fun z=>F z i j) O):
   actualFaceAxisWord actualFaceAmbientAxis I (fun z=>actualGraphFaceMetricPull F z i j) x=
   c*h*actualFaceAxisWord actualFaceAmbientAxis I (fun z=>F z i j) x:=by
   have v:=actualFace_axisWord_scaling_diagonal actualFaceAmbientAxis I (fun z=>F z i j) c J actualGraphFaceMetricSign actualFaceReflectLinear_axis O sm (rev xo)
   rw [read]
   change actualFaceAxisWord actualFaceAmbientAxis I (fun z=>c*F (J z) i j) x=c*h*actualFaceAxisWord actualFaceAmbientAxis I (fun z=>F z i j) (J x) at v
   rwa [fixed] at v
 have pull:ContDiffOn ℝ ∞ (fun z=>actualGraphFaceMetricPull G z i j) O:=by
   rw [read];exact contDiffOn_const.mul ((g i j).comp J.contDiff.contDiffOn rev)
 rw [actualFace_axisWord_sub_same_chart actualFaceAmbientAxis I _ _ O (g i j) pull xo]
 change actualFaceAxisWord actualFaceAmbientAxis I (fun z=>G z i j) x - actualFaceAxisWord actualFaceAmbientAxis I (fun z=>actualGraphFaceMetricPull G z i j) x=0
 apply sub_eq_zero.mpr
 calc
   _ = actualFaceAxisWord actualFaceAmbientAxis I (fun z=>B z i j) x := orig
   _ = actualFaceAxisWord actualFaceAmbientAxis I (fun z=>actualGraphFaceMetricPull B z i j) x := by rw [sym]
   _ = c*h*actualFaceAxisWord actualFaceAmbientAxis I (fun z=>B z i j) x := scale B (b i j)
   _ = c*h*actualFaceAxisWord actualFaceAmbientAxis I (fun z=>G z i j) x := congrArg (fun q:ℝ=>c*h*q) orig.symm
   _ = _ := (scale G (g i j)).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_signed_field_minus_its_true_two_normal_pullback_has_every_genuine_spacetime_derivative_zero_on_the_same_corner_of_that_reflected_room
