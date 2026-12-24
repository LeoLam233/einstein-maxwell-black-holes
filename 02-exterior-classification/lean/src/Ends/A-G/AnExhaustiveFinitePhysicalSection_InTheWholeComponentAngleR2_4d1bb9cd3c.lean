import C30RSeatEndsTheOriginalDegreeSectionItselfHasOneBalancedReferenceOnItsEntirePartlyMissingComponentAndEveryPositiveEventInItsRealNormalTubeIsAnActualTranslateWithItsUnboundedLogarithmicTime
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C]

/-- A true old cut on positive radius in the same moving normal cylinder.
The whole bulk germ is recorded on the selected physical side, with every
angular neighbourhood allowed.  There is no limiting or bounded clock. -/
def OriginalPositiveOldSectionGraphAt (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside)
 (F:StationaryFlow C)(G:Ω×C→M)(y:C)(p:M):Prop:=
 ∃(time:ℝ×C→ℝ)(Y:ℝ×C→M),Y (0,y)=p ∧ ContinuousAt Y (0,y) ∧
  (∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),0<z.1→ContinuousAt time z ∧
    Y z=H.flow.eval (time z) (G ((z.1,z.1),F.eval (-(time z)) z.2)) ∧ ∃q:H.outside,q.val=Y z ∧ q∈S₁) ∧
  ∀N∈𝓝 y,∀b>0,∀ᶠ m:M in 𝓝 p,∀q:H.outside,q.val=m→q∈S₁→∃r∈Ioo (0:ℝ) b,∃i∈N,Y (r,i)=m

/-- A physical bulk germ is pushed back by the actual inverse angle label,
not by invertibility of the angular stationary recut on a radius sphere. -/
theorem an_exhaustive_recut_on_the_genuine_local_angular_coordinates_is_a_positive_old_section_graph_in_the_same_full_component_label
 (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside)(F:StationaryFlow C)(G:Ω×C→M)
 (y:C)(p:M)(u:Ω)(x:C→Ω)(label:Ω→C)(xu:x y=u)
 (xx:∀ᶠ i in 𝓝 y,ContinuousAt x i ∧ label (x i)=i)(lu:ContinuousAt label u)
 (ly:label u=y)(ll:∀ᶠ w in 𝓝 u,x (label w)=w)
 (t:ℝ×Ω→ℝ)(Y:ℝ×Ω→M)(at0:Y (0,u)=p)(yc:ContinuousAt Y (0,u))
 (pos:∀ᶠ z:ℝ×Ω in 𝓝 ((0:ℝ),u),0<z.1→ContinuousAt t z ∧
   Y z=H.flow.eval (t z) (G ((z.1,z.1),F.eval (-(t z)) (label z.2))) ∧ ∃q:H.outside,q.val=Y z∧q∈S₁)
 (bulk:∀N∈𝓝 u,∀b>0,∀ᶠ m:M in 𝓝 p,∀q:H.outside,q.val=m→q∈S₁→∃r∈Ioo (0:ℝ) b,∃i∈N,Y (r,i)=m):
 OriginalPositiveOldSectionGraphAt H S₁ F G y p:=by
 let α:=fun w:ℝ×C=>(w.1,x w.2)
 have a0:α (0,y)=(0,u):=Prod.ext rfl xu
 have near:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),ContinuousAt x z.2 ∧ label (x z.2)=z.2:=(continuous_snd.tendsto ((0:ℝ),y)).eventually xx
 have ac(z:ℝ×C)(h:ContinuousAt x z.2):ContinuousAt α z:=continuousAt_fst.prodMk (h.comp (f:=Prod.snd) continuousAt_snd)
 have hxy:ContinuousAt x y:=(Filter.Eventually.self_of_nhds xx).1
 have at':Tendsto α (𝓝 ((0:ℝ),y)) (𝓝 ((0:ℝ),u)):=a0 ▸ (ac _ hxy).tendsto
 refine ⟨t∘α,Y∘α,?_,?_,?_,?_⟩
 · change Y (α (0,y))=p;rw [a0,at0]
 · change Tendsto (Y∘α) (𝓝 ((0:ℝ),y)) (𝓝 (Y (α (0,y))));rw [a0];exact yc.tendsto.comp at'
 · filter_upwards [near,at'.eventually pos] with z hc hit
   intro r
   obtain ⟨tc,fiber,old⟩:=hit r
   refine ⟨tc.comp (f:=α) (ac z hc.1),?_,old⟩
   change Y (α z)=H.flow.eval (t (α z)) (G ((z.1,z.1),F.eval (-(t (α z))) z.2))
   change Y (α z)=H.flow.eval (t (α z)) (G ((z.1,z.1),F.eval (-(t (α z))) (label (x z.2)))) at fiber
   rwa [hc.2] at fiber
 · intro N n b bp
   have ln:label ⁻¹' N∈𝓝 u:=lu.tendsto (ly.symm ▸ n)
   have chosen:(label ⁻¹' N ∩ {w|x (label w)=w})∈𝓝 u:=inter_mem ln ll
   filter_upwards [bulk _ chosen b bp] with m hit
   intro q e old
   obtain ⟨r,hr,w,⟨hw,id⟩,val⟩:=hit q e old
   refine ⟨r,hr,label w,hw,?_⟩
   change Y (r,x (label w))=m
   rwa [id]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_exhaustive_recut_on_the_genuine_local_angular_coordinates_is_a_positive_old_section_graph_in_the_same_full_component_label
