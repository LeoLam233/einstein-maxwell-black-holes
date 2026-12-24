import C30RSeatSpin.OriginalPhysicalTheSameJointRawRosterKeepsLiteralMaterialCollarsBeforeSelectingTheActualOldSolverR2
import C30RSeatSpin.OriginalPhysicalTheSameNativeClockAndLiteralMaterialSphereProductsPayTheForwardRawCoresWithoutAnyOldEnergy

/-! The old filled solver keeps its outer spherical chart as a lifted
angular type, and keeps the raw material inner collars alongside the
normalized ones. Recover the same true outer target from the lifted chart
and extract a finite numbering of exactly these original marks. The
harmonic Cartesian (k), measured atlas and compact core are unchanged. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford C30RSeatEnds
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_matching_lifted_and_literal_angular_outer_charts_have_their_same_logarithmic_radial_target
    {Y:Type*} [TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y)) (l:OpenPartialHomeomorph Q (ℝ×ULift Y)) (b:ℝ)
    (src:l.source=e.source) (point:∀q,l q=((e q).1,ULift.up (e q).2))
    (ht:l.target=Ioi b×ˢ(univ:Set (ULift Y))) :
    e.target=Ioi b×ˢ(univ:Set Y) := by
  ext z
  constructor
  · intro hz
    let q:=e.symm z
    have qe:q∈e.source:=e.map_target hz
    have ql:q∈l.source:=src.symm ▸ qe
    have a:=l.map_source ql
    rw [ht,point q,show e q=z from e.right_inv hz] at a
    exact ⟨a.1,mem_univ _⟩
  · intro hz
    let w:ℝ×ULift Y:=(z.1,ULift.up z.2)
    have wl:w∈l.target:=by
      rw [ht]
      exact ⟨hz.1,mem_univ _⟩
    let q:=l.symm w
    have qe:q∈e.source:=src ▸ l.map_target wl
    have lhs:((e q).1,ULift.up (e q).2)=w:=(point q).symm.trans (l.right_inv wl)
    have l₁ : (e q).1=z.1 := congrArg (fun v:(ℝ×ULift Y)=>v.1) lhs
    have l₂ : (e q).2=z.2 := congrArg (fun v:(ℝ×ULift Y)=>v.2.down) lhs
    have eq:e q=z:=Prod.ext l₁ l₂
    simpa only [eq] using e.map_source qe

theorem the_exact_raw_and_normalized_collars_of_the_same_solved_book_supply_full_material_forward_products_and_the_identical_harmonic_ADM_domains
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    (R:OriginalC30RSignedDegreeSection H)
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (C₀ C:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (e:∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph Q (ℝ×↥i.val))
    (U:∀i:edgeComponents R.sectionSet,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) C₀ (some i))
    (raw:C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D C₀ e)
    (k:OpenPartialHomeomorph Q SpaceModel) (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ) (rp:0<r) (native:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (l:OpenPartialHomeomorph Q (ℝ×ULift ActualEndUnitSphere)) (a:ℝ)
    (ltar:l.target=Ioi a×ˢ(univ:Set (ULift ActualEndUnitSphere)))
    (outerRoom:(C.room none:Set Q)=l.source) (outerDepth:C.depth none=fun q=>(l q).1)
    (src:l.source=eAF.source) (point:∀q,l q=((eAF q).1,ULift.up (eAF q).2))
    (rad:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖)
    (registered:∀i,(C.room (some i):Set Q)=(U i).chart.source ∧ C.depth (some i)=fun q=>((U i).chart q).1)
    (A:ActualSpatialMetricAtlas Q) :
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q).target) →
    ∃ (n:ℕ)(mark:Fin n≃edgeComponents R.sectionSet)
      (W:∀i:edgeComponents R.sectionSet,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (D i) C A),
      let I:=fun i:Fin n=>(W (mark i)).I
      let T:Option (Fin n)→ℕ→Set Q:=fun
        | none,j=>{q|q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
        | some i,j=>{q|q∈(I i).source ∧ (j:ℝ)<(I i q).1}
      Pairwise (fun i j=>Disjoint (I i).source (I j).source) ∧
      (∀ j:ℕ,IsCompact (⋃i,T i j)ᶜ) ∧
      ∃ R₀:ℝ,k.target={y|R₀<‖y‖} ∧
        ContMDiffOn CutModel CutModel ∞ k.symm k.target ∧
        ∀y∈k.target,(N.product (0,k.symm y)).val=
          restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ y) := by
  classical
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  intro ai
  let E := edgeComponents R.sectionSet
  letI : Finite E :=
    (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).1.to_subtype
  letI : Fintype E := Fintype.ofFinite E
  let mark : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  have ht:=the_matching_lifted_and_literal_angular_outer_charts_have_their_same_logarithmic_radial_target eAF l a src point ltar
  have room:(C.room none:Set Q)=eAF.source:=outerRoom.trans src
  have dep:C.depth none=fun q=>(eAF q).1 :=
    outerDepth.trans (funext fun q=>congrArg Prod.fst (point q))
  obtain ⟨raw₀,data⟩:=raw
  let lo:=fun i:E=> -Real.log (raw₀ i)
  have orig (i:E) :
      (C₀.room (some i):Set Q)=(e i).source ∧
      C₀.depth (some i)=(fun q=>(e i q).1) ∧ (e i).target=Ioi (lo i)×ˢ(univ:Set ↥i.val) ∧
      ∀s>lo i,∀y:↥i.val,∃r:↥(Ioo (0:ℝ) (D i).a),
        r.val=Real.exp (-s) ∧ (e i).symm (s,y)=(D i).b (r,y) := by
    obtain ⟨one,two,_,tar,_,value⟩:=data i
    exact ⟨one,two,tar,value⟩
  let W:∀i:E,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (D i) C A :=
    fun i=>Classical.choice (every_actual_mark_of_one_fixed_original_matched_roster_pays_its_old_native_cutoff_and_literal_material_spherical_chart_from_its_own_normalized_smooth_clock_and_compact_core
      adm R D C₀ C eAF U e a lo ht room dep registered orig A ai i)
  obtain ⟨R₀,_,_,_,kt,arg,_,kinv,cut⟩:=native
  have outer (q:Q) (hq:q∈(C.room none:Set Q)) :
      q∈k.source ∧ 0<‖k q‖ ∧ C.depth none q=Real.log ‖k q‖ := by
    have qAF:q∈eAF.source:=room ▸ hq
    have coord:q∈k.source ∧ r<‖k q‖:=by
      change q∈{z:Q|z∈k.source ∧ r<‖k z‖}
      rwa [←arg]
    exact ⟨coord.1,rp.trans coord.2,(congrFun dep q).trans (rad q qAF)⟩
  obtain ⟨sep,compact⟩:=
    the_same_original_normalized_clock_and_its_literal_raw_spherical_writers_supply_compact_forward_cores_in_the_actual_ADM_cartesian_chart
      R D C A W k outer mark
  exact ⟨Fintype.card E,mark,W,sep,compact,R₀,kt,kinv,cut⟩

#print axioms the_matching_lifted_and_literal_angular_outer_charts_have_their_same_logarithmic_radial_target
#print axioms the_exact_raw_and_normalized_collars_of_the_same_solved_book_supply_full_material_forward_products_and_the_identical_harmonic_ADM_domains
end
end EMClassification.Tod3.Recovery
