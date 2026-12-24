import C30RTod5EveryOriginalPhysicalAngleWritesItsLiteralOwnSmoothChartInTheCommonFillingModelR2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

private theorem c30rTod5TheLiteralNativeOverlapGermsOfAnAtlasPayItsOwnManifold
    {X I E:Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] (A:I→OpenPartialHomeomorph X E)
    (cover:∀x:X,∃i,x∈(A i).source)
    (smooth:∀i j z,z∈((A i).symm.trans (A j)).source→∃F:E→E,
      (fun u=>(A j) ((A i).symm u))=ᶠ[𝓝 z]F ∧ ContDiffAt ℝ ∞ F z):
    ∃B:ChartedSpace E X,let _ : ChartedSpace E X:=B
      IsManifold 𝓘(ℝ,E) ∞ X ∧ atlas E X=range A ∧
       ∀x:X,x∈(chartAt E x).source ∧ ∃i,chartAt E x=A i:=by
  classical
  let k:=fun x:X=>Classical.choose (cover x)
  have own(x:X):x∈(A (k x)).source:=Classical.choose_spec (cover x)
  let B:ChartedSpace E X:={atlas:=range A,chartAt:=fun x=>A (k x),mem_chart_source:=own,chart_mem_atlas:=fun x=>⟨k x,rfl⟩}
  refine ⟨B,?_⟩
  let _ : ChartedSpace E X:=B
  have aa:atlas E X=range A:=rfl
  have mf:IsManifold 𝓘(ℝ,E) ∞ X:=by
    apply isManifold_of_contDiffOn 𝓘(ℝ,E) ∞ X
    intro a b ia ib
    rw [aa] at ia ib
    obtain ⟨i,rfl⟩:=ia
    obtain ⟨j,rfl⟩:=ib
    intro u hu
    have marked:u∈((A i).symm.trans (A j)).source:=hu.1
    obtain ⟨F,eq,sc⟩:=smooth i j u marked
    have cmp:ContDiffAt ℝ ∞ (fun v=>(A j) ((A i).symm v)) u:=sc.congr_of_eventuallyEq eq
    exact cmp.contDiffWithinAt
  exact ⟨mf,aa,fun x=>⟨own x,k x,rfl⟩⟩

/-- The parameter map is the given homeomorphism, not a smooth identification
selected after changing either the ambient labels or their inverse reader. -/
theorem c30rTod5_writing_the_same_continuous_angular_labels_in_their_given_native_chart_preserves_manifold_smoothness_both_directions
 {C X E:Type*}[TopologicalSpace C][TopologicalSpace X][NormedAddCommGroup E][NormedSpace ℝ E]
 [ChartedSpace E X][IsManifold 𝓘(ℝ,E) ∞ X]
 (e:C≃ₜX):
 ∃ch:ChartedSpace E C,letI:ChartedSpace E C:=ch
   IsManifold 𝓘(ℝ,E) ∞ C ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm:=by
 classical
 let c:=fun i:X=>chartAt E i
 let a:=fun i:X=>e.toOpenPartialHomeomorph.trans (c i)
 have cover(y:C):∃i,y∈(a i).source:=⟨e y,mem_univ _,mem_chart_source E _⟩
 have sc(i:X)(v:X)(h:v∈(c i).source):ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (c i) v:=
   (contMDiffOn_chart (I:=𝓘(ℝ,E)) (x:=i)).contMDiffAt ((c i).open_source.mem_nhds h)
 have si(i:X)(v:E)(h:v∈(c i).target):ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (c i).symm v:=
   (contMDiffOn_chart_symm (I:=𝓘(ℝ,E)) (x:=i)).contMDiffAt ((c i).open_target.mem_nhds h)
 obtain ⟨ch,man,_,sel⟩:=c30rTod5TheLiteralNativeOverlapGermsOfAnAtlasPayItsOwnManifold a cover (by
   intro i j z hz
   have pt:z∈(c i).target:=hz.1.1
   have qs:(c i).symm z∈(c j).source:=by
     have v:=hz.2.2
     change e (e.symm ((c i).symm z))∈(c j).source at v
     simpa only [e.apply_symm_apply] using v
   refine ⟨(c j)∘(c i).symm,Eventually.of_forall (fun u=>?_),contMDiffAt_iff_contDiffAt.mp ((sc j _ qs).comp z (si i _ pt))⟩
   change (c j) (e (e.symm ((c i).symm u)))=(c j) ((c i).symm u)
   rw [e.apply_symm_apply])
 letI:ChartedSpace E C:=ch
 letI:IsManifold 𝓘(ℝ,E) ∞ C:=man
 have localData(y:C):∃i,y∈(a i).source ∧ ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (a i) y ∧ ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (a i).symm (a i y):=by
   obtain ⟨mem,i,eq⟩:=sel y
   refine ⟨i,eq ▸ mem,?_,?_⟩
   · rw [←eq]
     exact (contMDiffOn_chart (I:=𝓘(ℝ,E)) (x:=y)).contMDiffAt ((chartAt E y).open_source.mem_nhds mem)
   · rw [←eq]
     exact (contMDiffOn_chart_symm (I:=𝓘(ℝ,E)) (x:=y)).contMDiffAt ((chartAt E y).open_target.mem_nhds ((chartAt E y).map_source mem))
 refine ⟨ch,man,?_,?_⟩
 · intro y
   obtain ⟨i,h,f,_⟩:=localData y
   have hy:e y∈(c i).source:=h.2
   have g:(e:C→X)=ᶠ[𝓝 y] (c i).symm ∘ (a i):=by
     filter_upwards [(a i).open_source.eventually_mem h] with v hv
     exact ((c i).left_inv hv.2).symm
   exact ((si i _ ((c i).map_source hy)).comp y f).congr_of_eventuallyEq g
 · intro x
   obtain ⟨i,h,_,back⟩:=localData (e.symm x)
   have hx:x∈(c i).source:=by
     have hh:=h.2
     change e (e.symm x)∈(c i).source at hh
     simpa only [e.apply_symm_apply] using hh
   have ev:a i (e.symm x)=c i x:=congrArg (c i) (e.apply_symm_apply x)
   rw [ev] at back
   have g:(e.symm:X→C)=ᶠ[𝓝 x] (a i).symm ∘ (c i):=by
     filter_upwards [(c i).open_source.eventually_mem hx] with v hv
     exact congrArg e.symm ((c i).left_inv hv).symm
   exact (back.comp x (sc i x hx)).congr_of_eventuallyEq g
 
/-- Present the actual outer spherical angle in the same universe as
the genuine inner labels. This is a chart transport of the existing
outer sphere, not a new ADM coordinate or a new physical cut. -/
theorem c30rTod5_a_literal_angular_homeomorphism_lifts_the_same_smooth_log_product_in_both_directions
    {Q X Y E:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q]
    [TopologicalSpace X][TopologicalSpace Y][NormedAddCommGroup E][NormedSpace ℝ E]
    [ChartedSpace E X][IsManifold 𝓘(ℝ,E) ∞ X]
    (F:Y≃ₜX)(e:OpenPartialHomeomorph Q (ℝ×X))(l:ℝ)
    (target:e.target=Ioi l×ˢ(univ:Set X))
    (ef:ContMDiffOn CutModel (RModel.prod 𝓘(ℝ,E)) ∞ e e.source)
    (ei:ContMDiffOn (RModel.prod 𝓘(ℝ,E)) CutModel ∞ e.symm e.target) :
    ∃ch:ChartedSpace E Y, letI:ChartedSpace E Y:=ch
    ∃k:OpenPartialHomeomorph Q (ℝ×Y),
      IsManifold 𝓘(ℝ,E) ∞ Y ∧ k.source=e.source ∧ k.target=Ioi l×ˢ(univ:Set Y) ∧
      (∀q,k q=((e q).1,F.symm (e q).2)) ∧
      ContMDiffOn CutModel (RModel.prod 𝓘(ℝ,E)) ∞ k k.source ∧
      ContMDiffOn (RModel.prod 𝓘(ℝ,E)) CutModel ∞ k.symm k.target :=by
  obtain ⟨ch,man,forwards,backwards⟩:=
    c30rTod5_writing_the_same_continuous_angular_labels_in_their_given_native_chart_preserves_manifold_smoothness_both_directions (E:=E) F
  letI:ChartedSpace E Y:=ch
  letI:IsManifold 𝓘(ℝ,E) ∞ Y:=man
  let I:=RModel.prod 𝓘(ℝ,E)
  let A:ℝ×X≃ₜℝ×Y:=(Homeomorph.refl ℝ).prodCongr F.symm
  let k:=e.trans A.toOpenPartialHomeomorph
  have af:ContMDiff I I ∞ A:=contMDiff_fst.prodMk (backwards.comp contMDiff_snd)
  have ai:ContMDiff I I ∞ A.symm:=contMDiff_fst.prodMk (forwards.comp contMDiff_snd)
  have src:k.source=e.source:=by
    ext q
    change (q∈e.source∧e q∈(univ:Set (ℝ×X)))↔q∈e.source
    simp
  have dst:k.target=Ioi l×ˢ(univ:Set Y):=by
    ext z
    change (z∈(univ:Set (ℝ×Y))∧A.symm z∈e.target)↔z∈Ioi l×ˢ(univ:Set Y)
    rw [target]
    simp [A]
  refine ⟨ch,k,man,src,dst,(fun _=>rfl),?_,?_⟩
  · change ContMDiffOn CutModel I ∞ (A∘e) k.source
    rw [src]
    exact af.comp_contMDiffOn ef
  · change ContMDiffOn I CutModel ∞ (e.symm∘A.symm) k.target
    exact ei.comp ai.contMDiffOn (fun _ h=>h.2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_writing_the_same_continuous_angular_labels_in_their_given_native_chart_preserves_manifold_smoothness_both_directions
#print axioms EMClassification.Tod4.c30rTod5_a_literal_angular_homeomorphism_lifts_the_same_smooth_log_product_in_both_directions
