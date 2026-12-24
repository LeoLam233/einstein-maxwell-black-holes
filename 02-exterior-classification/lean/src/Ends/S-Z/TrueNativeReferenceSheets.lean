import C30RSeatEndsOriginalSourceRosterAtTheTrueCore
import C30RSeatEndsPhysicalInverseRooms
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Count the actual inverses of this reference, not a list of candidate
charts. Beyond the image of each chosen genuine rim, all inverse points
are finite, mutually separated, and persist as exactly those sheets in
one target neighbourhood. The underlying set is the positive-radius source,
not an artificial endpoint added to the orbit space. -/
theorem all_inverse_points_of_a_native_original_reference_over_a_deep_orbit_are_finite_and_its_only_sheets_over_one_common_neighbourhood
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {c:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R c)
    (r:↥(Ioo (0:ℝ) D.a))(small:r.val<D.use)
    (q:OrbitSpace H.flow H.outside)(V K:Set (OrbitSpace H.flow H.outside))
    (vo:IsOpen V)(vq:q∈V)(vk:V⊆K)(kc:IsCompact K)(rim:∀y,D.b (r,y)∉K):
    let X:=↥(Ioo (0:ℝ) D.a)×↥c.val
    let deep:Set X:={x|x.1.val<r.val}
    let T:Set X:={x|x∈deep ∧ D.b x=q}
    T.Finite ∧ ∃W:Set (OrbitSpace H.flow H.outside),IsOpen W ∧ q∈W ∧ W⊆V ∧
      ∃(B:T→OpenPartialHomeomorph X (OrbitSpace H.flow H.outside))(U:T→Set X),
       Pairwise (fun p t=>Disjoint (U p) (U t)) ∧
       (∀p:T,IsOpen (U p) ∧ p.val∈U p ∧ U p⊆(B p).source ∧ U p⊆deep ∧
          EqOn D.b (B p) (U p) ∧ W⊆(B p).target ∧ MapsTo (B p).symm W (U p) ∧ BijOn D.b (U p) W) ∧
       {x:X|x∈deep ∧ D.b x∈W}=⋃p:T,U p:=by
  classical
  intro X deep T
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI:T2Space (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitT2
  let inc:X→ℝ×↥c.val:=fun x=>(x.1.val,x.2)
  have incl:Topology.IsOpenEmbedding (Subtype.val:↥(Ioo (0:ℝ) D.a)→ℝ):=isOpen_Ioo.isOpenEmbedding_subtypeVal
  have emb:Topology.IsEmbedding inc:=incl.isEmbedding.prodMap (Homeomorph.refl ↥c.val).isEmbedding
  have od:IsOpen deep:=isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
  have co:IsCompact {x:X|x∈deep ∧ D.b x∈K}:=by
    apply emb.isCompact_iff.mpr
    have eq:inc '' {x:X|x∈deep ∧ D.b x∈K}=(fun z:ℝ × ↥c.val=>∃ x:↥(Ioo (0:ℝ) D.a),z.1=x.val ∧ x.val<r.val ∧ D.b (x,z.2)∈K):=by
      ext z;constructor
      · rintro ⟨x,⟨xr,hit⟩,rfl⟩;exact ⟨x.1,rfl,xr,hit⟩
      · rintro ⟨a,ra,below,hit⟩;exact ⟨(a,z.2),⟨below,hit⟩,Prod.ext ra.symm rfl⟩
    rw [eq];exact D.shelf r small K kc rim
  have charts(x:X)(hx:x∈deep):∃e:OpenPartialHomeomorph X (OrbitSpace H.flow H.outside),x∈e.source ∧ e.source⊆deep ∧ EqOn D.b e e.source:=by
    obtain ⟨B,src,_,eq⟩:=D.native x
    refine ⟨B.restr deep,?_,?_,?_⟩
    · rw [B.restr_source' _ od];exact ⟨src,hx⟩
    · rw [B.restr_source' _ od];exact inter_subset_right
    · intro z _;exact (eq z).symm
  exact actual_local_reference_inverses_on_one_true_compact_shelf_cover_one_common_deep_neighborhood_and_no_other_branch_enters deep D.b D.continuous.continuousOn q V K vo vq vk co charts
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_inverse_points_of_a_native_original_reference_over_a_deep_orbit_are_finite_and_its_only_sheets_over_one_common_neighbourhood
