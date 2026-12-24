import C30RSeatSpin.OriginalPhysicalCartesianBallHasItsOneGenuineRelativeOrientationAtTheCenter
import C30RSeatSpin.OriginalPhysicalClosedExcisionPreservesEveryActualPositiveDegreeRelativeClass
import C30RSeatSpin.OriginalPhysicalCoreInteriorLocalHomologyUsesItsOwnActualHalfSpaceChart

/-! The real local orientation generator at every strictly interior point
of the *same* original compact cut. The only change of coordinates is
that point's own genuine half-space chart restricted to a real ball;
the chosen cycle is pushed back through this chart and actual excision. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity Metric Tod4 EMClassification.Tod3.SpinClifford
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private theorem nativeOriginalCrossUniversePushComposition
    {X₀ : Type*} {Y₀ : Type*} {Z₀ : Type*}
    [TopologicalSpace X₀] [TopologicalSpace Y₀] [TopologicalSpace Z₀]
    (f : C(Y₀,Z₀)) (g : C(X₀,Y₀)) (n : ℕ) :
    nativeChainPush (f.comp g) n=(nativeChainPush f n).comp (nativeChainPush g n) := by
  apply Finsupp.lhom_ext
  intro s a
  have t : Finsupp.single s a=a • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
  rw [t,map_smul,map_smul]
  congr 1
  simp only [LinearMap.comp_apply,nativeChainPush_on_generator,ContinuousMap.comp_assoc]

private theorem originalSameDegreeBoundaryCrossUniversePush
    (f : C(X,Y)) (n : ℕ) (z : NativeChain X (n+1)) :
    originalStandardDegreeBoundary Y n (nativeChainPush f (n+1) z)=
      nativeChainPush f n (originalStandardDegreeBoundary X n z) := by
  have h : (originalStandardDegreeBoundary Y n).comp (nativeChainPush f (n+1))=
      (nativeChainPush f n).comp (originalStandardDegreeBoundary X n) := by
    apply Finsupp.lhom_ext
    intro p r
    have repr : Finsupp.single p r=r • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,
      original_standard_degree_boundary_reads_the_genuine_sum_of_faces,map_sum,ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun h z

private theorem originalSameThreeBoundaryCrossUniversePush (f : C(X,Y)) (z : NativeChain X 3) :
    nativeDel3 Y (nativeChainPush f 3 z)=nativeChainPush f 2 (nativeDel3 X z) := by
  calc
    _=originalStandardDegreeBoundary Y 2 (nativeChainPush f 3 z) :=
      (original_standard_degree_boundary_three_is_the_same_native_boundary _).symm
    _=nativeChainPush f 2 (originalStandardDegreeBoundary X 2 z) := originalSameDegreeBoundaryCrossUniversePush f 2 z
    _=_ := congrArg (nativeChainPush f 2) (original_standard_degree_boundary_three_is_the_same_native_boundary _)

theorem an_actual_continuous_pair_map_pushes_the_same_chain_into_its_true_relative_subspace
    (f : C(X,Y)) (B : Set X) (D : Set Y) (hit : MapsTo f B D) (n : ℕ)
    (z : NativeChain X n) (hz : z∈originalChainIn B n) :
    nativeChainPush f n z∈originalChainIn D n := by
  obtain ⟨w,rfl⟩:=hz
  let f₀ : C(B,D) := ⟨fun x=>⟨f x.val,hit x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let i : C(B,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let j : C(D,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  refine ⟨nativeChainPush f₀ n w,?_⟩
  change nativeChainPush j n (nativeChainPush f₀ n w)=nativeChainPush f n (nativeChainPush i n w)
  have eq : j.comp f₀=f.comp i := rfl
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply,
    ←nativeOriginalCrossUniversePushComposition,
    ←nativeOriginalCrossUniversePushComposition,eq]

theorem a_genuine_homeomorphism_of_actual_pairs_transports_its_same_relative_third_orientation_generator
    (e : X ≃ₜ Y) (B : Set X) (D : Set Y)
    (fwd : MapsTo e B D) (rev : MapsTo e.symm D B)
    (R : OriginalRelativeThirdGenerator B) :
    Nonempty (OriginalRelativeThirdGenerator D) := by
  let f : C(X,Y) := ⟨e,e.continuous⟩
  let g : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  have gf : g.comp f=ContinuousMap.id X := by ext x; exact e.symm_apply_apply x
  have fg : f.comp g=ContinuousMap.id Y := by ext y; exact e.apply_symm_apply y
  have gx (n : ℕ) (z : NativeChain X n) : nativeChainPush g n (nativeChainPush f n z)=z := by
    rw [←LinearMap.comp_apply,←nativeOriginalCrossUniversePushComposition,gf]
    exact (pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain) n z
  have fy (n : ℕ) (z : NativeChain Y n) : nativeChainPush f n (nativeChainPush g n z)=z := by
    rw [←LinearMap.comp_apply,←nativeOriginalCrossUniversePushComposition,fg]
    exact (pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain) n z
  let C := nativeChainPush f 3 R.cycle
  have closed : nativeDel3 Y C∈originalChainIn D 2 := by
    change nativeDel3 Y (nativeChainPush f 3 R.cycle)∈_
    rw [originalSameThreeBoundaryCrossUniversePush]
    exact an_actual_continuous_pair_map_pushes_the_same_chain_into_its_true_relative_subspace f B D fwd 2 _ R.closed
  refine ⟨⟨C,closed,?_,?_⟩⟩
  · rintro ⟨v,hv⟩
    have H := an_actual_continuous_pair_map_pushes_the_same_chain_into_its_true_relative_subspace g D B rev 3 _ hv
    refine R.nonzero ⟨nativeChainPush g 4 v,?_⟩
    rw [map_add,←originalSameDegreeBoundaryCrossUniversePush] at H
    change nativeChainPush g 3 (nativeChainPush f 3 R.cycle)+_∈_ at H
    rw [gx] at H
    exact H
  · intro z hz
    let v := nativeChainPush g 3 z
    have hv : nativeDel3 X v∈originalChainIn B 2 := by
      dsimp only [v]
      rw [originalSameThreeBoundaryCrossUniversePush]
      exact an_actual_continuous_pair_map_pushes_the_same_chain_into_its_true_relative_subspace g D B rev 2 _ hz
    obtain ⟨a,w,hw⟩:=R.spans v hv
    have H := an_actual_continuous_pair_map_pushes_the_same_chain_into_its_true_relative_subspace f B D fwd 3 _ hw
    rw [map_add,map_add,map_smul,←originalSameDegreeBoundaryCrossUniversePush] at H
    change nativeChainPush f 3 (nativeChainPush g 3 z)+a • C+_∈_ at H
    rw [fy] at H
    exact ⟨a,nativeChainPush f 4 w,H⟩

variable {X : Type u} [TopologicalSpace X]

theorem actual_closed_excision_transports_the_same_true_relative_three_generator_to_its_original_ambient_pair
    (B Z : Set X) (cl : IsClosed Z) (within : Z⊆interior B)
    (G : OriginalRelativeThirdGenerator (Subtype.val ⁻¹' B : Set (Zᶜ : Set X))) :
    Nonempty (OriginalRelativeThirdGenerator B) := by
  let U := Zᶜ
  let V : Set U := Subtype.val ⁻¹' B
  let i : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let C := nativeChainPush i 3 G.cycle
  have c₀ : originalActualRelativeDegreeCycle V 2 G.cycle := by
    change originalStandardDegreeBoundary U 2 G.cycle∈_
    rw [original_standard_degree_boundary_three_is_the_same_native_boundary]
    exact G.closed
  have c₁ : nativeDel3 X C∈originalChainIn B 2 := by
    dsimp only [C]
    rw [nativeDel3_push]
    exact original_subspace_membership_ascends_into_the_same_ambient_space U B _ G.closed
  refine ⟨⟨C,c₁,?_,?_⟩⟩
  · intro hn
    have h : originalActualRelativeDegreeNull B 2 (nativeSubspacePush U 3 G.cycle) := hn
    exact G.nonzero ((an_actual_relative_positive_degree_cycle_bounds_in_the_excision_subspace_if_and_only_if_it_bounds_in_the_original_pair
      B Z cl within 2 G.cycle c₀).2 h)
  · intro z hz
    have cz : originalActualRelativeDegreeCycle B 2 z := by
      change originalStandardDegreeBoundary X 2 z∈_
      rw [original_standard_degree_boundary_three_is_the_same_native_boundary]
      exact hz
    obtain ⟨s,hs,w,hw⟩:=every_actual_relative_positive_degree_class_has_a_genuine_representative_away_from_each_excisable_closed_subspace
      B Z cl within 2 z cz
    have hS : nativeDel3 U s∈originalChainIn V 2 := by
      change originalStandardDegreeBoundary U 2 s∈originalChainIn V 2 at hs
      rw [original_standard_degree_boundary_three_is_the_same_native_boundary] at hs
      exact hs
    obtain ⟨a,v,hv⟩:=G.spans s hS
    let L := nativeChainPush i 3 s
    let v' := nativeChainPush i 4 v
    have hV := original_subspace_membership_ascends_into_the_same_ambient_space U B _ hv
    change nativeChainPush i 3 (s+a • G.cycle+originalStandardDegreeBoundary U 3 v)∈_ at hV
    rw [map_add,map_add,map_smul,←original_standard_degree_boundary_pushes_each_same_real_face] at hV
    change L+a • C+originalStandardDegreeBoundary X 3 v'∈originalChainIn B 3 at hV
    change z+L+originalStandardDegreeBoundary X 3 w∈originalChainIn B 3 at hw
    have self : L+L=0 := by ext p; exact (show ∀c : ZMod 2,c+c=0 by decide) _
    refine ⟨a,w+v',?_⟩
    rw [map_add]
    have e : (z+L+originalStandardDegreeBoundary X 3 w)+(L+a • C+originalStandardDegreeBoundary X 3 v')
        =z+a • C+(originalStandardDegreeBoundary X 3 w+originalStandardDegreeBoundary X 3 v') := by
      calc
        _=(L+L)+(z+a • C+(originalStandardDegreeBoundary X 3 w+originalStandardDegreeBoundary X 3 v')) := by ac_rfl
        _=_ := by rw [self,zero_add]
    rw [←e]
    exact (originalChainIn B 3).add_mem hw hV

theorem the_actual_local_cartesian_room_gives_the_same_original_puncture_its_genuine_relative_orientation_generator
    [T1Space X] (U : Set X) (Uo : IsOpen U) (p : X) (hp : p∈U)
    (q : SpaceModel) (r : ℝ) (hr : 0<r) (χ : U ≃ₜ Metric.ball q r)
    (center : χ ⟨p,hp⟩=⟨q,Metric.mem_ball_self hr⟩) :
    Nonempty (OriginalRelativeThirdGenerator ({p}ᶜ : Set X)) := by
  let B := ({p}ᶜ : Set X)
  let Z := Uᶜ
  let W := Zᶜ
  have cl : IsClosed Z := Uo.isClosed_compl
  have Bo : IsOpen B := isClosed_singleton.isOpen_compl
  have included : Z⊆interior B := by
    rw [Bo.interior_eq]
    intro x hx e
    exact hx (e.symm ▸ hp)
  let E : W ≃ₜ Metric.ball q r := (Homeomorph.setCongr (compl_compl U)).trans χ
  let p₀ : W := ⟨p,by change p∈Uᶜᶜ; rw [compl_compl]; exact hp⟩
  let q₀ : Metric.ball q r := ⟨q,Metric.mem_ball_self hr⟩
  have Ec : E p₀=q₀ := center
  let V : Set W := Subtype.val ⁻¹' B
  let R : Set (Metric.ball q r) := {q₀}ᶜ
  have Hto : MapsTo E V R := by
    intro z hz
    change E z≠q₀
    intro e
    exact hz (congrArg Subtype.val (E.injective (e.trans Ec.symm)))
  have Hfrom : MapsTo E.symm R V := by
    intro y hy
    change (E.symm y).val≠p
    intro e
    have eq : E.symm y=p₀ := Subtype.ext e
    exact hy ((E.apply_symm_apply y).symm.trans ((congrArg E eq).trans Ec))
  obtain ⟨G⟩:=the_actual_three_dimensional_cartesian_room_has_its_one_true_nonbounding_mod_two_local_orientation_class_at_its_center q r hr
  obtain ⟨L⟩:=a_genuine_homeomorphism_of_actual_pairs_transports_its_same_relative_third_orientation_generator E.symm R V Hfrom Hto G
  exact actual_closed_excision_transports_the_same_true_relative_three_generator_to_its_original_ambient_pair B Z cl included L

theorem the_same_original_compact_truncation_has_its_one_true_relative_mod_two_orientation_generator_at_every_actual_interior_point
    {A : Type u} {I : Type v} [TopologicalSpace A] [T2Space X] [CompactSpace A]
    [ChartedSpace SpaceModel X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
    (C : I→ActualTopologicalProductCollar X A)
    (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I) :
    ∀ p : actualCollarTruncationCore C b J,p∉nativeActualCoreBoundary C b J →
      Nonempty (OriginalRelativeThirdGenerator ({p}ᶜ : Set (actualCollarTruncationCore C b J))) := by
  intro p inside
  let K := actualCollarTruncationCore C b J
  letI := actualNativeCoreHalfChartedSpace C b hb sep J
  let e : OpenPartialHomeomorph K (EuclideanHalfSpace 3) := chartAt (EuclideanHalfSpace 3) p
  have src : p∈e.source := mem_chart_source (EuclideanHalfSpace 3) p
  have pos : 0<(e p).val 0 := by
    by_contra hn
    have z : (e p).val 0=0 := le_antisymm (le_of_not_gt hn) (e p).property
    apply inside
    rw [←the_genuine_original_compact_pair_is_one_halfspace_manifold_whose_model_boundary_is_its_actual_cut_spheres C b hb sep J]
    change (𝓡∂ 3).IsBoundaryPoint p
    rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0=(e p).val 0
    exact z.symm
  obtain ⟨U,Uo,hU,r,hr,χ,hχ⟩:=an_actual_half_space_chart_at_a_strict_interior_point_owns_an_entire_true_open_cartesian_ball_room e p src pos
  exact the_actual_local_cartesian_room_gives_the_same_original_puncture_its_genuine_relative_orientation_generator
    U Uo p hU (e p).val r hr χ hχ

#print axioms a_genuine_homeomorphism_of_actual_pairs_transports_its_same_relative_third_orientation_generator
#print axioms actual_closed_excision_transports_the_same_true_relative_three_generator_to_its_original_ambient_pair
#print axioms the_same_original_compact_truncation_has_its_one_true_relative_mod_two_orientation_generator_at_every_actual_interior_point
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
