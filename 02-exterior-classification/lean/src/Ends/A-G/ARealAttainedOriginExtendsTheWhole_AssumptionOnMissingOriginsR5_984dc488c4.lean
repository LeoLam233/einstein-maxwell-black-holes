import C30RSeatEndsSmoothFullMaterialFlight
import C30RSeatEndsAtAnActuallyAttainedIntersectionTheWholePositiveAffineAxisOfTheChosenMissingArmIsTheOriginalRayFromThatSameOriginInEveryMaterialObserverGauge
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

/-- The reference parameter A on the ordinary sheet is genuine affine
time. The open and closed halves need not be in one preselected
coordinate room. One original unit flight from ANY two positive A's
still recovers the actual event, including when its original velocity
has to be reversed. -/
theorem the_two_positive_samples_on_an_actual_affinely_parameterized_half_ray_are_related_by_the_original_signed_canonical_exponential
    (H:ClassificationInput (M:=M) (S:=S))(c:ℝ→M×SpaceTimeModel)
    (ge:∀t:ℝ,0<t→H.GeoAt c t){a b:ℝ}(ap:0<a)(bp:0<b):
    H.actualExpBase ((c a).1,(b-a) • (c a).2)=(c b).1:=by
  let h:=b-a
  let f:=fun r:ℝ=>c (r+a)
  have posOn(u:ℝ)(hu:u∈Icc (0:ℝ) 1):0<h*u+a:=by
    calc
      0<min a b:=lt_min ap bp
      _≤h*u+a:=by
        rcases le_total a b with hab|hba
        · rw [min_eq_left hab];exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hab) hu.1)
        · rw [min_eq_right hba];have h':h*u≥h*1:=mul_le_mul_of_nonpos_left hu.2 (sub_nonpos.mpr hba)
          dsimp [h] at h' ⊢;linarith
  have flight:H.Flight 1 (phaseScale h (c a)) (phaseScale h (c b)):=by
    refine ⟨zero_le_one,fun u:ℝ=>phaseScale h (f (h*u)),?_,?_,?_⟩
    · simp [f]
    · simp [f,h]
    · intro u hu
      have shifted:H.GeoAt f (h*u):=(ge _ (posOn u hu)).shift
      exact shifted.affine_scale
  have eq := H.actualExpPhase_eq_of_true_flight (y:=phaseScale h (c b)) flight
  have base := congrArg (fun q : M × SpaceTimeModel => q.1) eq
  change (H.actualExpPhase (phaseScale h (c a))).1 = (phaseScale h (c b)).1
  exact base

/-- At just ONE actually attained label, the original event tends to p
and its actual affine velocity has a finite written limit. Pick a fixed
positive interior sample small enough that its return length times
the true velocity lies in the genuine smooth spacetime IVP at p.
All angular inputs are then read at that positive sample. Openness
of the IVP constructs a smooth joint signed continuation without
postulating uniform boundedness of the unknown foot across the labels,
or any spacetime representative at a missing label. -/
theorem one_attained_finite_affine_origin_and_the_smooth_positive_samples_of_its_very_own_ordinary_arm_construct_a_smooth_physical_signed_axis_room_across_that_origin
    [T2Space M](H:ClassificationInput (M:=M) (S:=S))(c:ℝ→E→M×SpaceTimeModel)
    (x:E)(p:M)(ge:∀y t,0<t→H.GeoAt (fun a=>c a y) t)
    (inP:Tendsto (fun t:ℝ=>(c t x).1) (𝓝[>] 0) (𝓝 p))
    (vel:∃v:SpaceTimeModel,Tendsto (fun t:ℝ=>chartForward p (c t x).1 (c t x).2) (𝓝[>] 0) (𝓝 v))
    (reg:∀a:ℝ,0<a→(c a x).1∈(extChartAt STModel p).source→∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,E) STModel ∞ (fun z:E=>(c a z).1) y ∧
      ContDiffAt ℝ ∞ (fun z:E=>chartForward p (c a z).1 (c a z).2) y):
    ∃a:ℝ,0<a ∧ let F:=fun z:ℝ×E=>H.actualExpBase ((c a z.2).1,(z.1-a) • (c a z.2).2)
      ∃U:Set (ℝ×E),IsOpen U ∧ ((0:ℝ),x)∈U ∧
        (∀z∈U,F z∈(extChartAt STModel p).source ∧ ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ F z) ∧
        (∀z∈U,0<z.1→F z=(c z.1 z.2).1) ∧ F (0,x)=p ∧
        ∀y:E,((0:ℝ),y)∈U→Tendsto (fun t:ℝ=>(c t y).1) (𝓝[>] 0) (𝓝 (F (0,y))):=by
  classical
  let e:=extChartAt STModel p
  have src:p∈e.source:=mem_extChartAt_source p
  obtain ⟨B,bs⟩:=actualChartIVP_exists_smooth H.g H.g_smooth H.lorentz p e.target (isOpen_extChartAt_target p) (Subset.refl _) (e p) (e.map_source src)
  have ec:ContinuousAt e p:=(continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds src)
  have hz:Tendsto (fun t:ℝ=> -t) (𝓝[>] 0) (𝓝 0):=by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨v,vc⟩:=vel
  have vv:Tendsto (fun t:ℝ=>(-t) • chartForward p (c t x).1 (c t x).2) (𝓝[>] 0) (𝓝 0):=by
    simpa only [zero_smul] using hz.smul vc
  have joint:Tendsto (fun t:ℝ=>(e (c t x).1,(-t) • chartForward p (c t x).1 (c t x).2)) (𝓝[>] 0) (𝓝 (e p,0)):= (ec.tendsto.comp inP).prodMk_nhds vv
  have s1 : ∀ᶠ a:ℝ in 𝓝[>] 0,0<a := self_mem_nhdsWithin
  have s2 : ∀ᶠ a:ℝ in 𝓝[>] 0,(c a x).1∈e.source := inP.eventually ((isOpen_extChartAt_source p).mem_nhds src)
  have s3 : ∀ᶠ a:ℝ in 𝓝[>] 0,(e (c a x).1,(-a) • chartForward p (c a x).1 (c a x).2)∈B.domain := joint.eventually (B.domain_open.mem_nhds B.domain_mem)
  obtain ⟨a,ap,ax,ad⟩:=(s1.and (s2.and s3)).exists
  let base:=fun y:E=>(c a y).1
  let field:=fun y:E=>chartForward p (c a y).1 (c a y).2
  let F:=fun z:ℝ×E=>H.actualExpBase (base z.2,(z.1-a) • (c a z.2).2)
  let V:=fun z:ℝ×E=>phaseIn p (base z.2,(z.1-a) • (c a z.2).2)
  obtain ⟨O,hO,oo,ox⟩:=mem_nhds_iff.mp ((reg a ap ax).and
    (show ∀ᶠ y in 𝓝 x,(c a y).1∈e.source from (reg a ap ax).self_of_nhds.1.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds ax)))
  have written (z:ℝ×E)(h:z.2∈O):ContDiffAt ℝ ∞ (fun b:ℝ×E=>e (base b.2)) z:=by
    have er:ContMDiffAt STModel STModel ∞ e (base z.2):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using (hO h).2)
    exact (contMDiffAt_iff_contDiffAt.mp (er.comp z.2 (hO h).1.1)).comp z contDiffAt_snd
  have fieldr(z:ℝ×E)(h:z.2∈O):ContDiffAt ℝ ∞ (fun b:ℝ×E=>chartForward p (base b.2) ((b.1-a) • (c a b.2).2)) z:=by
    apply ((contDiffAt_fst.sub contDiffAt_const).smul (((hO h).1.2).comp z contDiffAt_snd)).congr_of_eventuallyEq
    exact Eventually.of_forall (fun b:ℝ×E=>(chartForward p (base b.2)).map_smul (b.1-a) (c a b.2).2)
  have vr(z:ℝ×E)(h:z.2∈O):ContDiffAt ℝ ∞ V z:=(written z h).prodMk (fieldr z h)
  let U: Set (ℝ×E):=(Prod.snd ⁻¹' O)∩V ⁻¹' B.domain
  have ou:IsOpen U:=(show ContinuousOn V (Prod.snd ⁻¹' O) from fun z h=>(vr z h).continuousAt.continuousWithinAt).isOpen_inter_preimage (oo.preimage continuous_snd) B.domain_open
  have ux:((0:ℝ),x)∈U:=⟨ox,by change (e (c a x).1,chartForward p (c a x).1 ((0-a) • (c a x).2))∈B.domain;rw [zero_sub]; convert ad using 2 <;> exact (chartForward p (c a x).1).map_smul (-a) (c a x).2⟩
  have sample(z:ℝ×E)(h:z∈U):∀ᶠ b in 𝓝 z,F b∈e.source ∧ e (F b)=B.exp (V b):=
    H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase (fun b:ℝ×E=>base b.2) (fun b=>(b.1-a) • (c a b.2).2) z p (hO h.1).2 ((hO h.1).1.1.continuousAt.comp continuousAt_snd) (fieldr z h.1).continuousAt B h.2
  have smooth(z:ℝ×E)(h:z∈U):F z∈e.source ∧ ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ F z:=by
    have atF:=(sample z h).self_of_nhds.1
    have jet:ContDiffAt ℝ ∞ (e∘F) z:=((B.actual_exp_contDiffAt_infty bs h.2).comp z (vr z h.1)).congr_of_eventuallyEq ((sample z h).mono (fun _ j=>j.2))
    have back:ContMDiffAt STModel STModel ∞ e.symm (e (F z)):=(contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source atF))
    exact ⟨atF,((back.comp z (contMDiffAt_iff_contDiffAt.mpr jet)).congr_of_eventuallyEq ((sample z h).mono (fun b j=>(e.left_inv j.1).symm)))⟩
  have same(z:ℝ×E)(_:z∈U)(hp:0<z.1):F z=(c z.1 z.2).1:=
    the_two_positive_samples_on_an_actual_affinely_parameterized_half_ray_are_related_by_the_original_signed_canonical_exponential H (fun t=>c t z.2) (ge z.2) ap hp
  have axis(y:E)(yo:((0:ℝ),y)∈U):Tendsto (fun t:ℝ=>(c t y).1) (𝓝[>] 0) (𝓝 (F (0,y))):=by
    have line:Tendsto (fun t:ℝ=>(t,y)) (𝓝[>] 0) (𝓝 (0,y)):=(tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    apply ((smooth _ yo).2.continuousAt.tendsto.comp line).congr'
    filter_upwards [line.eventually (ou.mem_nhds yo),(self_mem_nhdsWithin:∀ᶠ t:ℝ in 𝓝[>] 0,0<t)] with t ht pos
    exact same (t,y) ht pos
  exact ⟨a,ap,U,ou,ux,smooth,same,tendsto_nhds_unique (axis x ux) inP,axis⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_attained_finite_affine_origin_and_the_smooth_positive_samples_of_its_very_own_ordinary_arm_construct_a_smooth_physical_signed_axis_room_across_that_origin
