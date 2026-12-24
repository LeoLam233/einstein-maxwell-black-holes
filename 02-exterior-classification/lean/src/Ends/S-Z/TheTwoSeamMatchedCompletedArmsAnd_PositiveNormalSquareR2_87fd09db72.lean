import C30RSeatEndsTheTrueCompactAngularSurfaceGluesItsPhysicallyRealizedNormalFlightGermsOnOneUniformPositiveQuadrantTubeWithoutAttachingAnAmbientCornerR3
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "N" => (ℝ×ℝ)

def originalMaterialOpenLift {E C:Type*}(ι:C→E)(V:Set E)(i:V)(z:C):V:=by
  classical
  exact if h:ι z∈V then ⟨ι z,h⟩ else i

theorem originalMaterialOpenLift_val {E C:Type*}(ι:C→E)(V:Set E)(i:V)(y:C)(h:ι y∈V):
    originalMaterialOpenLift ι V i y=⟨ι y,h⟩:=by
  classical
  simp [originalMaterialOpenLift,h]

theorem originalMaterialOpenLift_tendsto {E C:Type*}[TopologicalSpace E][TopologicalSpace C]
    (ι:C→E)(ic:Continuous ι)(V:Set E)(vo:IsOpen V)(i:V)(y:C)(h:ι y∈V):
    Tendsto (originalMaterialOpenLift ι V i) (𝓝 y) (𝓝 (⟨ι y,h⟩:V)):=by
  apply tendsto_subtype_rng.mpr
  apply (tendsto_congr' (f₁:=fun z:C=>(originalMaterialOpenLift ι V i z).val) (f₂:=ι) ?_).mpr (ic.tendsto y)
  filter_upwards [(vo.preimage ic).mem_nhds h] with z hz
  exact congrArg Subtype.val (originalMaterialOpenLift_val ι V i z hz)

def OriginalMixedNormalPatchIndex {E:Type*}(V:Bool→Set E):=Option (Σ b:Bool,↥(V b))

def originalMixedNormalPatchRoom {E C:Type*}(ι:C→E)(A:Bool→Set C)(W:Set C)(V:Bool→Set E)
    (U:∀s:Bool,↥(V s)→Set ↥(V s))(k:OriginalMixedNormalPatchIndex V):Set C:=
  match k with
  | none=>W
  | some ⟨s,i⟩=>A s ∩ (originalMaterialOpenLift ι (V s) i) ⁻¹' U s i

def originalMixedNormalPatchEvent {E C M:Type*}(ι:C→E)(V:Bool→Set E)
    (I:∀s:Bool,↥(V s)→N×↥(V s)→M)(J:N×C→M)(k:OriginalMixedNormalPatchIndex V)(z:N×C):M:=
  match k with
  | none=>J z
  | some ⟨s,i⟩=>I s i (z.1,originalMaterialOpenLift ι (V s) i z.2)

/-- Gluing is over the abstract ORIGINAL separated label; no injectivity
of its map to spacetime, or even an ambient value at omitted vertices,
is used.  The finite readers in the output are the given true arm IVPs
or the given material middle, literally. -/
theorem onsite_matching_original_arm_flights_and_their_genuine_material_middle_glue_over_the_whole_compact_separated_component_with_one_uniform_radius
    {E C M:Type*}[TopologicalSpace E][TopologicalSpace C][T2Space C][CompactSpace C]
    (ι:C→E)(ic:Continuous ι)(V:Bool→Set E)(vo:∀s,IsOpen (V s))(A:Bool→Set C)
    (ao:∀s,IsOpen (A s))(av:∀s,A s⊆ι ⁻¹' V s)(sep:Disjoint (A true) (A false))
    (W:Set C)(wo:IsOpen W)(cover:(univ:Set C)⊆A true∪(A false∪W))
    (U:∀s:Bool,↥(V s)→Set ↥(V s))(openU:∀s i,IsOpen (U s i) ∧ i∈U s i)
    (I:∀s:Bool,↥(V s)→N×↥(V s)→M)(J:N×C→M)(DOC:Set M)
    (doc:∀s i y,y∈U s i→∀ᶠ z:N×↥(V s) in 𝓝 (0,y),0<z.1.1→0<z.1.2→I s i z∈DOC)
    (localEq:∀s i j y,y∈U s i→y∈U s j→∀ᶠ z:N×↥(V s) in 𝓝 (0,y),0<z.1.1→0<z.1.2→I s i z=I s j z)
    (DocJ:∀y∈W,∀ᶠ z:N×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→J z∈DOC)
    (seam:∀s i y,(ha:y∈A s)→y∈W→(⟨ι y,av s ha⟩:V s)∈U s i→
       ∀ᶠ z:N×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→I s i (z.1,originalMaterialOpenLift ι (V s) i z.2)=J z):
    let D:=originalMixedNormalPatchRoom ι A W V U;let F:=originalMixedNormalPatchEvent ι V I J
    ∃(reader:C→OriginalMixedNormalPatchIndex V)(S:Finset C)(K:C→Set C)(ε:ℝ)(f:N×C→M),
      0<ε ∧ (∀i,IsCompact (K i) ∧ K i⊆D (reader i)) ∧ (∀y:C,∃i∈S,y∈interior (K i)) ∧
      ∀n:N,0<n.1→n.1<ε→0<n.2→n.2<ε→
       (∀y:C,f (n,y)∈DOC) ∧ ∀i∈S,∀y∈K i,f (n,y)=F (reader i) (n,y):=by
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
  have op(k:OriginalMixedNormalPatchIndex V):IsOpen (D k):=by
    cases k with
    | none=>exact wo
    | some k=>
      obtain ⟨s,i⟩:=k
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have mt:=originalMaterialOpenLift_tendsto ι ic _ (vo _) i y (av s hy.1)
      exact inter_mem ((ao s).mem_nhds hy.1) (mt ((openU s i).1.mem_nhds (unpack s i y hy)))
  have coverAt(y:C):∃k:OriginalMixedNormalPatchIndex V,y∈D k:=by
    have ax(s:Bool)(h:y∈A s):∃k:OriginalMixedNormalPatchIndex V,y∈D k:=by
      let i:V s:=⟨ι y,av s h⟩
      refine ⟨some ⟨s,i⟩,h,?_⟩
      change originalMaterialOpenLift ι (V s) i y∈U s i
      rw [originalMaterialOpenLift_val ι (V s) i y (av s h)]
      exact (openU s i).2
    rcases cover (mem_univ y) with a | a | m
    · exact ax true a
    · exact ax false a
    · exact ⟨none,m⟩
  have live(k:OriginalMixedNormalPatchIndex V)(y:C)(h:y∈D k):
      ∀ᶠ z:N×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→F k z∈DOC:=by
    cases k with
    | none=>exact DocJ y h
    | some k=>
      obtain ⟨s,i⟩:=k
      exact (cv s i y (av s h.1)).eventually (doc s i _ (unpack s i y h))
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
  choose reader atY using coverAt
  exact ⟨reader,a_compact_angular_surface_and_its_pairwise_compatible_true_physical_normal_flights_give_a_single_uniform_open_quadrant_tube_with_the_same_local_readers (fun y=>D (reader y)) (fun y=>op (reader y)) atY (fun y=>F (reader y)) DOC (fun i=>live (reader i)) (fun i j=>common (reader i) (reader j))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.onsite_matching_original_arm_flights_and_their_genuine_material_middle_glue_over_the_whole_compact_separated_component_with_one_uniform_radius
