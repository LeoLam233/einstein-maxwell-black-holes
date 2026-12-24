import C30RSeatEndsTheTwoSeamMatchedCompletedArmsAndTheirActualMaterialMiddleGlueOnTheOriginalCompactAngularLabelSurfaceIntoOneUniformPositiveNormalSquareR2
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "N" => (ℝ×ℝ)

/-- Read an arbitrary one of the original, possibly unselected charts from
the very same finite tube. Nothing is reconstructed or extended outside the
positive quadrant. -/
theorem a_fixed_uniform_physical_tube_with_compatible_native_readers_has_the_germ_of_every_incident_original_reader
    {C M I:Type*}[TopologicalSpace C](D:I→Set C)(J:I→N×C→M)
    (agree:∀i j y,y∈D i→y∈D j→∀ᶠ z:N×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→J i z=J j z)
    (read:C→I)(F:Finset C)(K:C→Set C)(ε:ℝ)(ep:0<ε)(f:N×C→M)
    (sub:∀i,K i⊆D (read i))(cover:∀y:C,∃i∈F,y∈interior (K i))
    (actual:∀v:N,0<v.1→v.1<ε→0<v.2→v.2<ε→∀i∈F,∀y∈K i,f (v,y)=J (read i) (v,y)):
    ∀i y,y∈D i→∀ᶠ z:N×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=J i z:=by
  intro j y hj
  obtain ⟨i,hi,hy⟩:=cover y
  have inside : ∀ᶠ z:N×C in 𝓝 (0,y), z.2∈K i :=
    (continuous_snd.continuousAt.eventually (isOpen_interior.mem_nhds hy)).mono (fun _ hz=>interior_subset hz)
  have ac : Continuous (fun z:N×C=>z.1.1):=continuous_fst.comp continuous_fst
  have bc : Continuous (fun z:N×C=>z.1.2):=continuous_snd.comp continuous_fst
  have pa : ∀ᶠ z:N×C in 𝓝 (0,y),z.1.1<ε := (ac.continuousAt).eventually (gt_mem_nhds ep)
  have pb : ∀ᶠ z:N×C in 𝓝 (0,y),z.1.2<ε := (bc.continuousAt).eventually (gt_mem_nhds ep)
  filter_upwards [inside,pa,pb,agree (read i) j y (sub i (interior_subset hy)) hj] with z inz za zb eq
  intro a b
  exact (actual z.1 a za b zb i hi z.2 inz).trans (eq a b)

theorem compatible_original_material_arm_and_middle_readers_agree_on_every_incident_positive_germ_in_the_original_component
    {E C M:Type*}[TopologicalSpace E][TopologicalSpace C]
    (ι:C→E)(ic:Continuous ι)(V:Bool→Set E)(vo:∀s,IsOpen (V s))(A:Bool→Set C)
    (ao:∀s,IsOpen (A s))(av:∀s,A s⊆ι ⁻¹' V s)(sep:Disjoint (A true) (A false))
    (W:Set C)(wo:IsOpen W)
    (U:∀s:Bool,↥(V s)→Set ↥(V s))
    (I:∀s:Bool,↥(V s)→N×↥(V s)→M)(J:N×C→M)
    (localEq:∀s i j y,y∈U s i→y∈U s j→∀ᶠ z:N×↥(V s) in 𝓝 (0,y),0<z.1.1→0<z.1.2→I s i z=I s j z)
    (seam:∀s i y,(ha:y∈A s)→y∈W→(⟨ι y,av s ha⟩:V s)∈U s i→
       ∀ᶠ z:N×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→I s i (z.1,originalMaterialOpenLift ι (V s) i z.2)=J z):
    let D:=originalMixedNormalPatchRoom ι A W V U;let F:=originalMixedNormalPatchEvent ι V I J
    ∀k l y,y∈D k→y∈D l→∀ᶠ z:N×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→F k z=F l z:=by
  classical
  intro D F
  let lift:=fun (s:Bool)(i:V s)(z:N×C)=>(z.1,originalMaterialOpenLift ι (V s) i z.2)
  have cv(s:Bool)(i:V s)(y:C)(h:ι y∈V s):Tendsto (lift s i) (𝓝 ((0:N),y)) (𝓝 (0,⟨ι y,h⟩)):=by
    have cx:Tendsto (Prod.snd:N×C→C) (𝓝 (0,y)) (𝓝 y):=continuous_snd.continuousAt
    exact (show Tendsto (Prod.fst:N×C→N) (𝓝 (0,y)) (𝓝 0) from continuous_fst.continuousAt).prodMk_nhds ((originalMaterialOpenLift_tendsto ι ic _ (vo _) i y h).comp cx)
  have unpack(s:Bool)(i:V s)(y:C)(hy:y∈D (some ⟨s,i⟩)): (⟨ι y,av s hy.1⟩:V s)∈U s i:=by
    have h:=hy.2
    change originalMaterialOpenLift ι (V s) i y∈U s i at h
    rwa [originalMaterialOpenLift_val ι (V s) i y (av s hy.1)] at h
  have mix(s:Bool)(i:V s)(y:C)(hi:y∈D (some ⟨s,i⟩))(h:y∈W):∀ᶠ z:N×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→F (some ⟨s,i⟩) z=J z:=
    seam s i y hi.1 h (unpack s i y hi)
  have common(k l:OriginalMixedNormalPatchIndex V)(y:C)(h:y∈D k)(h':y∈D l):
      ∀ᶠ z:N×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→F k z=F l z:=by
    cases k with
    | none=>
      cases l with
      | none=>exact Filter.Eventually.of_forall fun _ _ _=>rfl
      | some l=>obtain ⟨s,j⟩:=l;exact (mix s j y h' h).mono (fun _ e a b=>(e a b).symm)
    | some k=>
      obtain ⟨s,i⟩:=k
      cases l with
      | none=>exact mix s i y h h'
      | some l=>
        obtain ⟨t,j⟩:=l
        by_cases st:s=t
        · subst t
          have v:=av s h.1
          have eq:=(cv s i y v).eventually (localEq s i j _ (unpack s i y h) (unpack s j y h'))
          have staying:∀ᶠ z:N×C in 𝓝 (0,y),z.2∈A s:=continuous_snd.continuousAt ((ao s).mem_nhds h.1)
          filter_upwards [eq,staying] with z pair za
          intro a b
          have read:=pair a b
          change I s i (z.1,originalMaterialOpenLift ι (V s) i z.2)=I s j (z.1,originalMaterialOpenLift ι (V s) i z.2) at read
          change I s i (z.1,originalMaterialOpenLift ι (V s) i z.2)=I s j (z.1,originalMaterialOpenLift ι (V s) j z.2)
          rw [originalMaterialOpenLift_val ι (V s) i z.2 (av s za)] at read ⊢
          rw [originalMaterialOpenLift_val ι (V s) j z.2 (av s za)]
          exact read
        · exfalso
          cases s <;> cases t
          · exact st rfl
          · exact Set.disjoint_left.mp sep h'.1 h.1
          · exact Set.disjoint_left.mp sep h.1 h'.1
          · exact st rfl
  exact common
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_fixed_uniform_physical_tube_with_compatible_native_readers_has_the_germ_of_every_incident_original_reader
#print axioms EMClassification.C30RSeatEnds.compatible_original_material_arm_and_middle_readers_agree_on_every_incident_positive_germ_in_the_original_component
