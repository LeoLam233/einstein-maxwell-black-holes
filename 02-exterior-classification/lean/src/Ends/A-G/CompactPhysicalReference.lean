import C30RSeatEndsDeepPhysicalReference
import C30RSeatEndsUniformReferenceInverses
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- In the genuine positive collar of a physical marked section, its zero-time
reference is locally invertible with a common width. All radii sufficiently
close to the marked end miss every prescribed compact set of the original
orbit space. Fibre compactness uses a rim that misses the specified test
compact, not an assumption that an open complement must be compact. -/
theorem one_positive_original_section_recut_and_its_material_tube_produce_uniform_escape_and_compact_inverse_shelves_for_the_same_locally_invertible_physical_reference
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C][T2Space C][CompactSpace C]
    (l:C→edgeOf R.sectionSet)(P:StationaryFlow C)(pc:Continuous (fun w:ℝ×C=>P.eval w.1 w.2))
    (s:ℝ≃ₜℝ)(V:ℝ×(ℝ×C)→M)(u:C→ℝ)(h:ℝ×C→ℝ)
    (h0:∀y,h (0,y)=u y)(axis:∀y,V (0,(u y,y))=(l y).val.point)
    (native:∀t y,∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(t,y))∈G.source ∧
      V=ᶠ[𝓝 ((0:ℝ),(t,y))]G)
    (hc:∀y,ContinuousWithinAt h (Ici (0:ℝ) ×ˢ (univ:Set C)) (0,y))
    (ε δ:ℝ)(ep:0<ε)(dp:0<δ)(j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen)
    (read:∀r w,(j r w).val=V (r.val,w))
    (flow:∀r t y,(j r (t,P.eval t y)).val=H.flow.eval (s t) (j r (0,y)).val)
    (level:∀r∈Ioo (0:ℝ) δ,Continuous (fun y:C=>h (r,y)))
    (cut:∀r:↥(Ioo (0:ℝ) ε),r.val<δ→∀y,j r (h (r.val,y),y)∈R.sectionSet ∧
      H.actualOrbitProjection (j r (h (r.val,y),y))=H.actualOrbitProjection (j r (0,P.eval (-(h (r.val,y))) y))):
    ∃a>0,∃bound:a≤ε,∃r₀∈Ioc (0:ℝ) a,
      let get:=fun r:↥(Ioo (0:ℝ) a)=>(⟨r.val,r.property.1,r.property.2.trans_le bound⟩:Ioo (0:ℝ) ε)
      let b:=fun z:↥(Ioo (0:ℝ) a)×C=>H.actualOrbitProjection (j (get z.1) (0,z.2))
      Continuous b ∧ (∀x,∃G:OpenPartialHomeomorph (↥(Ioo (0:ℝ) a)×C) (OrbitSpace H.flow H.outside),
        x∈G.source ∧ b x∈G.target ∧ ∀z,G z=b z) ∧
      (∀K:Set (OrbitSpace H.flow H.outside),IsCompact K→∃v∈Ioo (0:ℝ) r₀,
        ∀r:↥(Ioo (0:ℝ) a),r.val<v→∀y,b (r,y)∉K) ∧
      ∀r:↥(Ioo (0:ℝ) a),r.val<r₀→∀K:Set (OrbitSpace H.flow H.outside),IsCompact K→
        (∀y,b (r,y)∉K)→IsCompact {z:ℝ×C|∃x:↥(Ioo (0:ℝ) a),z.1=x.val ∧ x.val<r.val ∧ b (x,z.2)∈K}:=by
  classical
  letI :T2Space (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitT2
  obtain ⟨a,ap,ae,bc,inv⟩:=the_actual_spacetime_inverses_at_one_compact_zero_clock_level_give_a_common_width_of_true_local_reference_branches_in_the_original_orbit_space H P pc s V ε ep j read flow (native 0)
  let get:=fun r:↥(Ioo (0:ℝ) a)=>(⟨r.val,r.property.1,r.property.2.trans_le ae⟩:Ioo (0:ℝ) ε)
  let b:=fun z:↥(Ioo (0:ℝ) a)×C=>H.actualOrbitProjection (j (get z.1) (0,z.2))
  let r₀:=min a δ
  have rp:0<r₀:=lt_min ap dp
  have ra:r₀≤a:=min_le_left _ _
  have rd:r₀≤δ:=min_le_right _ _
  let pick:ℝ→↥(Ioo (0:ℝ) a):=fun r=>if w:r∈Ioo (0:ℝ) r₀ then ⟨r,w.1,w.2.trans_le ra⟩ else ⟨r₀/2,half_pos rp,(half_lt_self rp).trans_le ra⟩
  have pk(r:ℝ)(w:r∈Ioo (0:ℝ) r₀):(pick r).val=r:=by simp only [pick,dif_pos w]
  have small(r:ℝ):(pick r).val<δ:=by
    by_cases w:r∈Ioo (0:ℝ) r₀
    · rw [pk r w];exact w.2.trans_le rd
    · simp only [pick,dif_neg w];exact (half_lt_self rp).trans_le rd
  let i:=fun z:ℝ×C=>j (get (pick z.1)) (0,z.2)
  let S₁:=fun z:ℝ×C=>(⟨j (get (pick z.1)) (h ((pick z.1).val,z.2),z.2),(cut _ (small _) _).1⟩:R.sectionSet)
  let phys:=fun z:ℝ×C=>V (z.1,(h z,z.2))
  let B:=fun z:ℝ×C=>H.actualOrbitProjection (i z)
  have value(y:C):phys (0,y)=(l y).val.point:=by
    change V (0,(h (0,y),y))=_;rw [h0,axis]
  have threshold(y:C):ContinuousWithinAt phys (Ici (0:ℝ)×ˢ(univ:Set C)) (0,y):=by
    obtain ⟨G,src,eq⟩:=native (u y) y
    have orig:ContinuousAt V ((0:ℝ),(u y,y)):=(G.continuousAt src).congr eq.symm
    let F:=fun z:ℝ×C=>(z.1,(h z,z.2))
    have fe:F (0,y)=((0:ℝ),(u y,y)):=by simp [F,h0]
    have cur:ContinuousAt V (F (0,y)):=fe.symm ▸ orig
    exact cur.comp_continuousWithinAt (continuousWithinAt_fst.prodMk ((hc y).prodMk continuousWithinAt_snd))
  have same(r:ℝ)(p:0<r)(h':r<r₀)(y:C):(S₁ (r,y)).val.val=phys (r,y):=by
    have rr:=read (get (pick r)) (h ((pick r).val,y),y)
    change (j _ _).val=V (r,(h (r,y),y))
    exact rr.trans (congrArg (fun t:ℝ=>V (t,(h (t,y),y))) (pk r ⟨p,h'⟩))
  have lev(r:ℝ)(w:r∈Ioo (0:ℝ) r₀):Continuous (fun y:C=>h (r,y)):=level r ⟨w.1,w.2.trans_le rd⟩
  have gr(r:ℝ)(w:r∈Ioo (0:ℝ) r₀)(y:C):
      H.actualOrbitProjection (S₁ (r,y)).val=B (r,P.eval (-(h (r,y))) y):=by
    have rr:=(cut (get (pick r)) (small r) y).2
    change H.actualOrbitProjection (j (get (pick r)) (h ((pick r).val,y),y))=_
    exact rr.trans (congrArg (fun t:ℝ=>B (r,P.eval (-(h (t,y))) y)) (pk r w))
  have cont:ContinuousOn B (Ioo 0 r₀×ˢ (univ:Set C)):=by
    rw [continuousOn_iff_continuous_restrict]
    let U:=Ioo (0:ℝ) r₀×ˢ (univ:Set C)
    let rad:=fun z:↥U=>(⟨z.val.1,z.property.1.1,z.property.1.2.trans_le ra⟩:Ioo (0:ℝ) a)
    have rc:Continuous rad:=(continuous_fst.comp continuous_subtype_val).subtype_mk _
    have joint:Continuous (fun z:↥U=>(rad z,z.val.2)):=rc.prodMk (continuous_snd.comp continuous_subtype_val)
    apply (bc.comp joint).congr
    intro z
    exact congrArg (fun x:↥(Ioo (0:ℝ) a)=>b (x,z.val.2)) (Subtype.ext (pk z.val.1 z.property.1).symm)
  obtain ⟨escape,shelves⟩:=actual_positive_section_reconstruction_alone_produces_escape_of_the_entire_stationary_reference_and_compact_local_inverse_fibres_past_every_true_working_rim R r₀ rp l S₁ phys value threshold same P pc i h lev gr cont
  refine ⟨a,ap,ae,r₀,⟨rp,ra⟩,bc,inv,?_,?_⟩
  · intro K kc
    obtain ⟨v,vp,vr,missing⟩:=escape K kc
    refine ⟨v,⟨vp,vr⟩,?_⟩
    intro r rr y member
    apply missing r.val r.property.1 rr y
    change b (pick r.val,y)∈K
    have re:pick r.val=r:=Subtype.ext (pk r.val ⟨r.property.1,rr.trans vr⟩)
    rwa [re]
  · intro r smallR K kc misses
    have rr:r.val∈Ioo (0:ℝ) r₀:=⟨r.property.1,smallR⟩
    have re:pick r.val=r:=Subtype.ext (pk r.val rr)
    have no(y:C):B (r.val,y)∉K:=by change b (pick r.val,y)∉K;rw [re];exact misses y
    have compact:=shelves r.val rr K kc no
    convert compact using 1
    ext z
    constructor
    · rintro ⟨x,e,less,mem⟩
      have w:z.1∈Ioo (0:ℝ) r.val:=⟨e.symm ▸ x.property.1,e.symm ▸ less⟩
      have fix:pick z.1=x:=Subtype.ext ((pk z.1 ⟨w.1,w.2.trans smallR⟩).trans e)
      exact ⟨w,show b (pick z.1,z.2)∈K by rwa [fix]⟩
    · rintro ⟨w,hit⟩
      have fix: (pick z.1).val=z.1:=pk z.1 ⟨w.1,w.2.trans smallR⟩
      exact ⟨pick z.1,fix.symm,fix.symm ▸ w.2,hit⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_positive_original_section_recut_and_its_material_tube_produce_uniform_escape_and_compact_inverse_shelves_for_the_same_locally_invertible_physical_reference
