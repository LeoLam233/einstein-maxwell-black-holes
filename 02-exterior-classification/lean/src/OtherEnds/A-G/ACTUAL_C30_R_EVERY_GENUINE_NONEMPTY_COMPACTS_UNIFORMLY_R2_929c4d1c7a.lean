import DOC_ACTUAL_CUT_PROJECTION_PROPER
import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_FINITE_SECTION_AND_ITS_BALANCED_REFERENCE_HAVE_IDENTICAL_PROJECTED_RADIUS_LAYERS_BY_THE_INTERMEDIATE_VALUE_THEOREM_ON_THE_ACTUAL_MOVING_ANGLE_ORBIT_EVEN_FOR_UNBOUNDED_HEIGHT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- C30R 1931: the *new* closed acausal section is not assumed to lie in
the old cut, nor to be a global graph of the stationary flow. Fix just
one of its actual points; bracket that point and independently all the
lifts of a quotient compact set by the same true chosen far line. -/
theorem ClassificationInput.every_real_nonempty_closed_acausal_section_of_the_original_DOC_has_proper_projection_to_the_stationary_orbit_space
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside) (cc:IsClosed C) (ne:C.Nonempty)
    (ach:∀ a b:H.outside,a∈C→b∈C→CausalIn H.g H.timeDirection H.outside a b→a=b) :
    IsProperMap (fun p:C=>H.actualOrbitProjection p.val) := by
  let N:=H.actualOutsideOpen
  let Q:=OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤:ENat):WithTop ENat) Q:=H.actualOrbitIsManifold
  let _ : T2Space Q:=H.actualOutsideOrbitT2
  let _ : SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  let π:N→Q:=H.actualOrbitProjection
  have hπ:Continuous π:=H.actualOrbitProjection_smooth.continuous
  obtain ⟨t,_,e,_,hinv,coord,flow⟩:=H.actualSmoothAffineProduct
  let σ:Q→N:=fun q=>e.symm (0,q)
  have hσ:Continuous σ:=hinv.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  let y:=H.selectedEnd.ι x
  let γ:=fun s:ℝ=>H.flow.eval s y
  have line:∀{a b:ℝ},a<b→Chronological H.g H.timeDirection (γ a) (γ b):=by
    intro a b h
    exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T H.complete_generator y
      (H.futureGeneratorOnOriginalTailOrbit (show y∈endTail H.selectedEnd.ι H.R from ⟨x,hx,rfl⟩)) h
  obtain ⟨p₀,pC⟩:=ne
  obtain ⟨a₀,b₀,anch⟩:=H.actualFixedEndCompactBracket x hx {p₀} isCompact_singleton
  have low:Chronological H.g H.timeDirection (γ a₀) p₀.val:=(anch p₀ (mem_singleton _)).1
  have high:Chronological H.g H.timeDirection p₀.val (γ b₀):=(anch p₀ (mem_singleton _)).2
  have no {u v:H.outside} (hu:u∈C)(hv:v∈C)(h:Chronological H.g H.timeDirection u.val v.val):False:=by
    have same:=ach u v hu hv (H.outside_causal_of_chronological h)
    rw [same] at h
    exact H.outside_chronological_irrefl v h
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hπ.comp continuous_subtype_val,?_⟩
  intro K KC
  obtain ⟨a,b,br⟩:=H.actualFixedEndCompactBracket x hx (σ '' K) (KC.image hσ)
  have slab:IsCompact (e.symm '' (Icc (a₀-b) (b₀-a) ×ˢ K)):=
    (isCompact_Icc.prod KC).image hinv.continuous
  have cb:IsCompact (C∩π ⁻¹' K):=by
    apply slab.of_isClosed_subset (cc.inter (KC.isClosed.preimage hπ))
    rintro p ⟨cp,pk⟩
    have rep:e.symm (t p,π p)=p:=by rw [←coord p];exact e.symm_apply_apply p
    have travel:H.flow.eval (t p) (σ (π p)).val=p.val:=
      (flow (t p) (π p)).symm.trans (congrArg Subtype.val rep)
    obtain ⟨early,late⟩:=br (σ (π p)) ⟨π p,pk,rfl⟩
    have lower:a₀-b≤t p:=by
      by_contra bad
      have shifted:=H.stationary_chronological (t p) late
      rw [travel,←H.flow.add] at shifted
      have phys:Chronological H.g H.timeDirection p.val (γ (t p+b)):=shifted
      exact no cp pC ((phys.trans (line (show t p+b<a₀ by linarith only [lt_of_not_ge bad]))).trans low)
    have upper:t p≤b₀-a:=by
      by_contra bad
      have shifted:=H.stationary_chronological (t p) early
      rw [←H.flow.add,travel] at shifted
      have phys:Chronological H.g H.timeDirection (γ (t p+a)) p.val:=shifted
      exact no pC cp ((high.trans (line (show b₀<t p+a by linarith only [lt_of_not_ge bad]))).trans phys)
    exact ⟨(t p,π p),⟨⟨lower,upper⟩,pk⟩,rep⟩
  have pre:(Subtype.val:C→N) ⁻¹' (C∩π ⁻¹' K)=(fun p:C=>H.actualOrbitProjection p.val) ⁻¹' K:=by
    ext p
    change (p.val∈C ∧ π p.val∈K)↔π p.val∈K
    exact and_iff_right p.property
  rw [←pre]
  exact cc.isClosedEmbedding_subtypeVal.isCompact_preimage cb

/-- Pointwise genuine physical finite limits of the S₁ collar already
give uniform escape of its *reference* collar. The limiting boundary
map is not presumed injective, continuous in y, or contained in the
space of stationary orbits. -/
theorem ClassificationInput.the_genuine_local_limits_of_the_finite_section_at_nonDOC_points_force_all_original_balanced_angle_layers_to_escape_every_quotient_compact_set
    (H:ClassificationInput (M:=M) (S:=S)) (S₁:Set H.outside) (closed:IsClosed S₁) (ne:S₁.Nonempty)
    (ach:∀ a b:H.outside,a∈S₁→b∈S₁→CausalIn H.g H.timeDirection H.outside a b→a=b)
    {R C:Type*} [TopologicalSpace R][T2Space R][TopologicalSpace C][T2Space C][CompactSpace C]
    (P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
    (i:R×C→H.actualOutsideOpen)(h:R×C→ℝ)(hc:Continuous h)(L:Filter R) :
    let A:=fun z:R×C=>(z.1,P.eval (-(h z)) z.2)
    let G:=fun z:R×C=>restrictedOrbitFlow H.flow H.outside (fun a _ hy=>H.outside_stationary a hy) (h z) (i (A z))
    (∀ z,G z∈S₁) →
    (∀ c:C,∃ p:M,p∉H.outside ∧ Tendsto (fun z:R×C=>(G z).val) (L ×ˢ 𝓝 c) (𝓝 p)) →
    ∀ K:Set (OrbitSpace H.flow H.outside),IsCompact K→
      ∀ᶠ r in L,∀ y:C,H.actualOrbitProjection (i (r,y))∉K := by
  classical
  intro A G onSection ends K KC
  let _ : T2Space M:=H.hausdorff
  have proper:=H.every_real_nonempty_closed_acausal_section_of_the_original_DOC_has_proper_projection_to_the_stationary_orbit_space S₁ closed ne ach
  let Z:Set M:=(fun x:S₁=>x.val.val) '' ((fun x:S₁=>H.actualOrbitProjection x.val) ⁻¹' K)
  have Zc:IsCompact Z:=(proper.isCompact_preimage KC).image (continuous_subtype_val.comp continuous_subtype_val)
  have here (z:R×C) (n:(G z).val∉Z):H.actualOrbitProjection (G z)∉K:=by
    intro hit
    exact n ⟨⟨G z,onSection z⟩,hit,rfl⟩
  have small(c:C):∃ D∈L,∃V:Set C,IsOpen V∧c∈V∧∀r∈D,∀y∈V,(G (r,y)).val∉Z:=by
    obtain ⟨p,pOut,arrive⟩:=ends c
    have miss:p∉Z:=by rintro ⟨w,_,d⟩;exact pOut (d ▸ w.val.property)
    have n:{z:R×C|(G z).val∉Z}∈L ×ˢ 𝓝 c:=arrive (Zc.isClosed.isOpen_compl.mem_nhds miss)
    obtain ⟨D,dL,V,vC,sub⟩:=Filter.mem_prod_iff.mp n
    obtain ⟨V',vv,op,atc⟩:=_root_.mem_nhds_iff.mp vC
    exact ⟨D,dL,V',op,atc,fun r dr y vy=>sub (show (r,y)∈D×ˢV from ⟨dr,vv vy⟩)⟩
  choose D dL V op atC sub using small
  obtain ⟨T,cover⟩:=(isCompact_univ (X:=C)).elim_finite_subcover V op
    (fun y _=>mem_iUnion.mpr ⟨y,atC y⟩)
  have uniform (J:Finset C):∀ᶠ r in L,∀c∈J,r∈D c:=by
    induction J using Finset.induction_on with
    | empty => exact Eventually.of_forall (by simp)
    | @insert a J _ ih =>
      filter_upwards [dL a,ih] with r ra hr
      intro c cj
      rcases Finset.mem_insert.mp cj with eq|v
      · simpa only [eq] using ra
      · exact hr c v
  have none:∀ᶠ r in L,∀y:C,H.actualOrbitProjection (G (r,y))∉K:=by
    filter_upwards [uniform T] with r rr
    intro y
    obtain ⟨v,m⟩:=mem_iUnion.mp (cover (mem_univ y))
    obtain ⟨vt,yv⟩:=mem_iUnion.mp m
    exact here (r,y) (sub v r (rr v vt) y yv)
  obtain ⟨_,_,_,_,_,_,equal⟩:=H.other_end_actual_unbounded_stationary_graph_reaches_every_angle_on_its_own_orbit_and_has_the_same_physical_quotient_at_every_radius P pc i h hc
  exact (equal L K).mp none
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_genuine_local_limits_of_the_finite_section_at_nonDOC_points_force_all_original_balanced_angle_layers_to_escape_every_quotient_compact_set
