import C30RTod6EverySufficientlyFarActualHarmonicComparisonSphereOfTheOriginalRosterUniformlyControlsItsPhysicalSharpKillingAngleAllTheWayToZero
import C30RTod5EveryLateTrueHarmonicOuterRimContainsOneActualOriginalTimelikeReferenceOrbitOnItsOwnClosedCutR2
import C30RSeatSpin.OriginalPhysicalTheSameActualCutOnTheTrueRetainedPageHasExactlyItsPhysicalComparisonSpheresR2

namespace EMClassification.Tod4
open Set Function Filter Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The physical exterior sphere exhausts the outer portion of the *same*
compact cut. In particular, the part not decided by a timelike Killing
angle has exactly the original inner labels of that cut; it does not
contain unmatched outer marks or a supplementary cap boundary. -/
theorem c30rTod6_the_full_timelike_original_harmonic_sphere_and_only_the_original_inner_marks_partition_the_real_boundary_of_every_genuine_cut_above_one_early_depth
    {I:Type*}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))
    (b floor:ℝ)(native:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF b)
    (logRead:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i))(i₀:I)
    (openFar:(e i₀).source=eAF.source)(readFar:∀q,(e i₀ q).1=(eAF q).1)
    (away:Pairwise (Disjoint on (fun i=>(e i).source)))
    (gap:∀q:C30RBase H,c30rOldKillingNormAtBase N q<1):
    ∃b₀>floor,∀h:I→ℝ,b₀<h i₀→
      let v:ActualEndUnitSphere→C30RBase H:=fun a=>k.symm (Real.exp (h i₀) • a.val)
      let K:=c30rTod5SameOriginalCut e h
      IsCompact (range v) ∧ range v⊆K ∧
      (∀p∈range v,0<c30rOldKillingNormAtBase N p ∧ c30rOldKillingNormAtBase N p<1) ∧
      (∀p,p∈range v ↔ p∈(e i₀).source ∧ (e i₀ p).1=h i₀) ∧
      (∀(φ:I→ℝ→ℝ),C30RTod5SamePhysicalCutRadius e h φ→
        (∀i,IsClosed {q:C30RBase H|q∈(e i).source ∧ h i≤(e i q).1})→∀q,
        q∈(K \ interior K) \ range v ↔
          ∃i: I,i≠i₀ ∧ ∃y:Y i,(h i,y)∈(e i).target ∧ (e i).symm (h i,y)=q):=by
  classical
  letI:T2Space (C30RBase H):=H.actualOutsideOrbitT2
  obtain ⟨b₁,h₁,outer⟩:=
    c30rTod6_every_sufficiently_far_genuine_harmonic_sphere_in_the_actual_original_cap_roster_itself_pays_its_sharp_Killing_angle_before_choosing_any_positive_parameter_band_or_filling_root
      adm N Q k eAF b floor native logRead e i₀ openFar readFar away gap
  obtain ⟨b₂,_,field⟩:=
    c30rTod5_the_same_harmonic_outer_rim_locates_a_real_retained_timelike_origin_before_choosing_the_filling
      adm N k eAF b floor native logRead e i₀ openFar readFar away
  obtain ⟨r,rb,rp,rc,kt,es,_⟩:=native
  let b₀:=max (max b₁ b₂) 0
  have m₁:b₁≤b₀:=(le_max_left _ _).trans (le_max_left _ _)
  have m₂:b₂≤b₀:=(le_max_right _ _).trans (le_max_left _ _)
  refine ⟨b₀,h₁.trans_le m₁,?_⟩
  intro h depth v K
  have hd:0<h i₀:=(le_max_right _ _).trans_lt depth
  obtain ⟨compact,marks,_⟩:=outer h (m₁.trans_lt depth)
  have outerAt(p:C30RBase H):p∈range v ↔ p∈(e i₀).source ∧ (e i₀ p).1=h i₀:=by
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(marks a).1,(marks a).2.1⟩
    · rintro ⟨pe,pd⟩
      have inAF:p∈eAF.source:=openFar ▸ pe
      have ld:Real.log ‖k p‖=h i₀:=(logRead p inAF).symm.trans ((readFar p).symm.trans pd)
      have kp:p∈k.source:=((show p∈{x|x∈k.source∧b<‖k x‖} from es ▸ inAF)).1
      have nz:0<‖k p‖:=by
        by_contra hn
        have z:‖k p‖=0:=le_antisymm (le_of_not_gt hn) (norm_nonneg _)
        rw [z,Real.log_zero] at ld
        exact (ne_of_gt hd) ld.symm
      have rad:Real.exp (h i₀)=‖k p‖:=by rw [←ld,Real.exp_log nz]
      let a:ActualEndUnitSphere:=⟨(‖k p‖)⁻¹ • k p,by
        change (‖k p‖)⁻¹ • k p∈Metric.sphere (0:SpaceModel) 1
        rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz),inv_mul_cancel₀ nz.ne']⟩
      refine ⟨a,?_⟩
      change k.symm (Real.exp (h i₀) • ((‖k p‖)⁻¹ • k p))=p
      rw [rad,smul_smul,mul_inv_cancel₀ nz.ne',one_smul,k.left_inv kp]
  refine ⟨compact,?_,?_,outerAt,?_⟩
  · rintro p ⟨a,rfl⟩;exact (marks a).2.2
  · rintro p ⟨a,rfl⟩
    obtain ⟨u,U,eq,_,_,_,neg⟩:=field h (m₂.trans_lt depth) a
    change H.actualOrbitProjection ⟨H.selectedEnd.ι u.val,U⟩=v a at eq
    rw [eq] at neg
    have zero : c30rSourceRoom N (v a) (c30rBaseOrigin H (v a))=(N.product (0,v a)).val :=
      c30rSourceRoom_reads_graph_event N (v a) (fun _=>0)
    have positive : 0<c30rOriginalF H (N.product (0,v a)).val := neg_pos.mpr neg
    refine ⟨?_,gap _⟩
    change 0<c30rOriginalF H (c30rSourceRoom N (v a) (c30rBaseOrigin H (v a)))
    rw [zero]
    exact positive
  · intro φ cut high
    let P:OpenPartialHomeomorph (C30RBase H) (C30RBase H):=OpenPartialHomeomorph.refl _
    have keep:K⊆P.source:=fun _ _=>Set.mem_univ _
    have fr:frontier (P '' K) = ⋃i,(fun y:Y i=>P ((e i).symm (h i,y))) '' {y|(h i,y)∈(e i).target}:=
      (c30rTod2_the_same_original_cut_in_its_real_positive_page_is_connected_and_has_exactly_the_true_comparison_spheres_as_its_frontier
        e h cut high away P keep).2.2.2
    have idK:P '' K=K:=by
      ext p
      change (∃q∈K,q=p) ↔ p∈K
      simp
    rw [idK] at fr
    change frontier K=⋃i,(fun y:Y i=>(e i).symm (h i,y)) '' {y|(h i,y)∈(e i).target} at fr
    intro q
    constructor
    · rintro ⟨⟨qK,notInt⟩,notOut⟩
      have qF:q∈frontier K:=⟨subset_closure qK,notInt⟩
      rw [fr] at qF
      obtain ⟨i,y,yr,eq⟩:=mem_iUnion.mp qF
      refine ⟨i,?_,y,yr,eq⟩
      intro isi₀
      have qi:q∈(e i).source ∧ (e i q).1=h i:=by
        rw [←eq]
        exact ⟨(e i).map_target yr,congrArg Prod.fst ((e i).right_inv yr)⟩
      exact notOut ((outerAt q).2 (isi₀ ▸ qi))
    · rintro ⟨i,ii,y,yr,eq⟩
      have F:q∈frontier K:=by rw [fr];exact mem_iUnion.mpr ⟨i,y,yr,eq⟩
      have closed:IsClosed K:=cut.compactCut.isClosed
      have qK:q∈K:=by have cl:q∈closure K:=F.1; rwa [closed.closure_eq] at cl
      refine ⟨⟨qK,F.2⟩,?_⟩
      intro extQ
      have qO:q∈(e i₀).source:=((outerAt q).1 extQ).1
      have qI:q∈(e i).source:=eq ▸ (e i).map_target yr
      exact Set.disjoint_left.mp (away ii) qI qO
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_full_timelike_original_harmonic_sphere_and_only_the_original_inner_marks_partition_the_real_boundary_of_every_genuine_cut_above_one_early_depth
