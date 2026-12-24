import C30RSeatSpin.OriginalPhysicalTheSameGaussFieldsHaveSimplyConnectedOwnChartRoomsWhileTheLiteralWholeADMChartAndItsHandStayUncut
import C30RSeatSpin.OriginalPhysicalTheActualCountedLogRosterAndItsOwnSmoothMaterialLevelsGiveTheEntireUncutPhysicalSpinAndADMFrame
import C30RSeatSpin.OriginalPhysicalTheSameMarkedSpinAtlasHasItsOneOriginalHandThroughoutEveryEntireConnectedChartTarget
import C30RSeatSpin.OriginalADMWholePolarTestBand
import integration_tod3.SpinActualTheTwoNativeStereographicRoomsAndTheirOwnPuncturedOverlapMakeEachPhysicalAngularSphereSimplyConnected

/-! At the same original admissible exterior, orient each native Spin
coframe with the handedness that was already measured by the original
Gauss book. All small simply connected chart domains are chosen inside
their own old charts, and the entire native ADM annulus remains a
single uncut chart. Its simply connected source follows from its actual
round harmonic target. Neither Gauss geometry nor the two original
physical currents is chosen again. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric MeasureTheory Tod4 SpinClifford PairedGeometry RestHarmonic
open SpinEnd
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)
local notation "ProdAngle" => ModelWithCorners.prod (𝓘(ℝ,ℝ)) Jℝ

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [ChartedSpace SpaceModel X] [IsManifold CutModel ∞ X] [SimplyConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X] [SecondCountableTopology X]
variable {I : Type*} {W : I→Type*} [Finite I] [∀i,TopologicalSpace (W i)]

theorem the_same_actual_whole_round_harmonic_adm_chart_is_simply_connected_without_restriction
    (e : OpenPartialHomeomorph X SpaceModel) (x₀ : e.source) (r : ℝ) (r₀ : 0≤r)
    (round : e.target={z : SpaceModel | r<‖z‖}) : SimplyConnectedSpace e.source := by
  letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨by simp [SpaceModel]⟩
  let n : ActualEndUnitSphere := ⟨endUnitAxis 0,by
    simpa only [Metric.mem_sphere,dist_zero_right] using Recovery.actual_recovery_end_axis_norm 0⟩
  letI : SimplyConnectedSpace ActualEndUnitSphere :=
    actual_spin_simple_connectivity_of_the_true_angular_sphere_with_its_two_real_stereographic_windows 2 (by decide) n
  obtain ⟨cv,band,_⟩ := Recovery.kn_actual_one_whole_original_harmonic_ADM_chart_gives_its_own_convex_logarithmic_spherical_band_without_any_change_of_its_spatial_coordinates
    e r r₀ round
  let J := Recovery.actualRecoveryLogRadiusInterval r
  letI : ContractibleSpace J := cv.contractibleSpace ⟨(band x₀).1.val,(band x₀).1.property⟩
  obtain ⟨C⟩ := ContractibleSpace.hequiv J Unit
  let E := ((ContinuousMap.HomotopyEquiv.refl ActualEndUnitSphere).prodCongr C).trans
    (Homeomorph.prodUnique ActualEndUnitSphere Unit).toHomotopyEquiv
  exact (band.toHomotopyEquiv.trans ((Homeomorph.prodComm J ActualEndUnitSphere).toHomotopyEquiv.trans E)).simplyConnectedSpace

theorem the_same_actual_original_gauss_book_and_its_own_finite_smooth_material_cut_levels_supply_a_whole_native_spin_with_its_true_uncut_adm_seed_and_original_mark
    (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A)
    {t R : X→ℝ} {electric magnetic : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t R electric magnetic) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (hand : ∀p,o.sign p (A.chart p p)=G.sigma p)
    (fw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source)
    (bw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (E : ∀i,OpenPartialHomeomorph X (ℝ×W i))
    (a d b : I→ℝ)
    (tar : ∀i,(E i).target=Ioi (a i) ×ˢ (univ : Set (W i)))
    (ad : ∀i,a i≤d i) (db : ∀i,d i<b i)
    (closed : ∀i,∀h>d i,IsClosed {q|q∈(E i).source ∧ h≤(E i q).1})
    (sep : Pairwise (fun i j=>Disjoint (E i).source (E j).source))
    (compact : IsCompact (⋃i,originalNativeLogStrictDepth (E i) (b i))ᶜ)
    (outer : I) (ADMpoint : X) (R₀ : ℝ) (R₀p : 0≤R₀)
    (round : (A.chart ADMpoint).target={z : SpaceModel | R₀<‖z‖})
    (af : (E outer).source⊆(A.chart ADMpoint).source)
    (wc : ∀i : {i : I // i≠outer},CompactSpace (W i.val))
    (ws : ∀i : {i : I // i≠outer},SimplyConnectedSpace (W i.val))
    (sphere : ∀i : {i : I // i≠outer},W i.val≃ₜactualTopologicalAngularStandardSphere)
    (origin : ∀i : {i : I // i≠outer},W i.val)
    (Z : {i : I // i≠outer}→Type*)
    [∀i,TopologicalSpace (Z i)] [∀i,T2Space (Z i)] [∀i,CompactSpace (Z i)]
    [∀i,ChartedSpace Ang (Z i)] [∀i,IsManifold Jℝ ∞ (Z i)]
    (F : ∀i,OpenPartialHomeomorph X (ℝ×Z i)) (r : {i : I // i≠outer}→ℝ)
    (inside : ∀i z,(r i,z)∈(F i).target)
    (ff : ∀i,ContMDiffOn CutModel ProdAngle ∞ (F i) (F i).source)
    (fb : ∀i,ContMDiffOn ProdAngle CutModel ∞ (F i).symm (F i).target)
    (same : ∀i,range (fun y : W i.val=>(E i.val).symm (b i.val,y))=
      range (fun z : Z i=>(F i).symm (r i,z)))
    (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
    (sym : ∀p z,z∈(A.chart p).target→∀ v w,A.metric p z v w=A.metric p z w v)
    (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    ∃ (B : ActualSpatialMetricAtlas X) (o' : RestActualSpatialClosedOrientedTwo B)
      (electric' magnetic' : RestActualSpatialDivergenceField B)
      (G' : ActualUnreflectedPhysicalPairedGeometry t R electric' magnetic') (G₁' : ActualHorizontalPairedFirstGeometry G')
      (S : ActualC30RMarkedSpinLift B),
      B.chart ADMpoint=A.chart ADMpoint ∧ B.volume=A.volume ∧ B.metric=A.metric ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p) (B.chart p).source) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p).symm (B.chart p).target) ∧
      (∀p q,ContDiffOn ℝ ∞ (B.transition p q) (B.spinOverlap p q)) ∧
      (∀p,SimplyConnectedSpace (B.chart p).source) ∧
      (∀p z,z∈(B.chart p).target→S.coframe p z=actualPhysicalOrientedSpinCoframe (G'.sigma p) (B.metric p z)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (B.chart ADMpoint)) ∧
      o'.sign=o.sign ∧ o'.form=o.form ∧
      G'.S=G.S ∧ G'.sigma=G.sigma ∧ G'.fE=G.fE ∧ G'.X=G.X ∧ G'.db=G.db ∧ G'.b=G.b ∧ G₁'.K=G₁.K ∧
      electric'.vector=electric.vector ∧ magnetic'.vector=magnetic.vector ∧
      electric'.divergence=electric.divergence ∧ magnetic'.divergence=magnetic.divergence := by
  have endSC := the_same_actual_whole_round_harmonic_adm_chart_is_simply_connected_without_restriction
    (A.chart ADMpoint) ⟨ADMpoint,A.memSource ADMpoint⟩ R₀ R₀p round
  obtain ⟨B,o',electric',magnetic',G',G₁',adm,vol,con,fw',bw',unit',sym',pos',diff',sub,metric,os,of,hand',
    slots,sign,fE,shift,db',shiftCov,K,e,z,de,dz⟩ :=
    the_original_gauss_book_owns_simply_connected_physical_chart_rooms_without_changing_any_field_or_its_entire_actual_adm_chart
      A o ADMpoint endSC G G₁ hand fw bw unit sym pos diff
  have rim (y : W outer) : (E outer).symm (b outer,y)∈(B.chart ADMpoint).source := by
    rw [adm]
    apply af
    apply (E outer).map_target
    rw [tar outer]
    exact ⟨(ad outer).trans_lt (db outer),mem_univ _⟩
  obtain ⟨S,physical,admSpin⟩ :=
    the_actual_counted_finite_log_roster_with_the_same_true_adm_chart_and_its_genuine_smooth_material_cut_levels_produces_the_whole_original_spin_lift_and_uncut_adm_frame
      B o' fw' bw' E a d b tar ad db closed sep compact outer ADMpoint rim wc ws sphere origin Z F r inside ff fb same con unit' sym' pos' diff'
  have mark : ∀p y,y∈(B.chart p).target→S.coframe p y=actualPhysicalOrientedSpinCoframe (G'.sigma p) (B.metric p y) := by
    intro p y hy
    rw [physical p y,the_original_locally_constant_chart_hand_is_its_literal_centre_mark_throughout_the_same_connected_target o' con p y hy,
      hand' p]
  exact ⟨B,o',electric',magnetic',G',G₁',S,adm,vol,metric,fw',bw',diff',con,mark,admSpin,os,of,
    slots,sign,fE,shift,db',shiftCov,K,e,z,de,dz⟩

#print axioms the_same_actual_original_gauss_book_and_its_own_finite_smooth_material_cut_levels_supply_a_whole_native_spin_with_its_true_uncut_adm_seed_and_original_mark
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
