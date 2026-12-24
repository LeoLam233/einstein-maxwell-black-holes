import C30RTod5TheSameSmoothRegularOldFiniteGraphHasZeroOriginalWrittenLapseAtItsActualTraceAndOneUniformSmallLapseBandR2
import C30RTod5TheTrueFiniteStationaryBoostAndAngularRotationAreTangentToTheVerySameOriginalRegularTrace

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)

def c30rTod5ActualFiniteAngularFoot (a:A):V :=
  a.1 • endUnitAxis 1+a.2 • endUnitAxis 2

/-- A smooth signed chamber of the actual old finite graph pays the
small-lapse comparison at every positive event in a genuine angular
neighborhood and a common small radial interval. The angular label can
be the actual moving co-rotating label, and the radius is its exact
hyperbolic radius multiplied by the cosine of the measured boost. -/
theorem c30rTod5_the_genuine_smooth_finite_old_graph_and_its_exact_positive_lapse_read_pay_the_uniform_small_lapse_in_its_own_angular_neighborhood
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(a:OpenPartialHomeomorph Y A)
    (ζ:ℝ×Y→Y)(N:Q→ℝ)(t:ℝ×Y→ℝ)(k b:ℝ)(y:Y)(ya:y∈a.source)
    (G:Cov2)(w:V→ℝ)(T:E→E)(U:Set V)(W:Set E)(Uo:IsOpen U)
    (wS:ContDiffOn ℝ ∞ w U)(TS:ContDiffOn ℝ ∞ T W)
    (Gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W)
    (gd:∀z∈W,IsUnit (G z).det)(sym:∀z∈W,(G z).transpose=G z):
    let j:=actualGraphTiltedRepackImmersion w
    let p:=actualGraphVerticalPhysicalSlope w
    let z:=c30rTod5ActualFiniteAngularFoot (a y)
    let F:=fun d:ℝ×Y=> (Real.exp (-d.1)*Real.cosh (t d)) • endUnitAxis 0 +
      c30rTod5ActualFiniteAngularFoot (a (ζ d))
    z∈U→MapsTo j U W→(∀x∈U,0<stationaryGraphPressure G p (j x))→
    (∀x∈U,x 0=0→w x=0)→(∀x∈U,T (j x) 0=k*x 0 ∧ T (j x) 1=k*w x)→
    (∀d∈e.target, ζ d∈a.source→|t d|≤b)→
    (∀d∈e.target,ζ d∈a.source→F d∈U→
      |N (e.symm d)|=|chartB G (j (F d)) (stationaryGraphNormalCoord G p (j (F d))) (T (j (F d)))|)→
    ∀ε>0,∃O:Set Y,IsOpen O ∧ y∈O ∧ ∃δ>0,
      ∀d∈e.target,ζ d∈O→Real.exp (-d.1)<δ→ |N (e.symm d)|<ε:=by
  intro j p z F zu jw pr zero slots tb read ε ep
  have z0:z 0=0:=by
    simp [z,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  let L:=fun x=>chartB G (j x) (stationaryGraphNormalCoord G p (j x)) (T (j x))
  have tang:=c30rTod5_the_true_original_boost_and_rotation_are_tangent_to_the_same_zero_height_finite_trace_in_its_regular_coordinates
    T w U Uo k wS zero slots
  obtain ⟨lc,lzero,_⟩:=
    c30rTod5_the_same_smooth_signed_finite_graph_has_zero_lapse_on_its_true_trace_and_uniform_small_lapse_on_a_compact_regular_band
      G w T U W Uo wS TS Gs gd sym {z} isCompact_singleton (fun x hx=> (mem_singleton_iff.mp hx).symm ▸ zu)
      jw pr tang (fun x hx _=>by
        have xz:x=z:=mem_singleton_iff.mp hx
        subst x
        exact ⟨z,mem_singleton z,z0,by rw [dist_self,z0]⟩)
  have lz:L z=0:=lzero z zu z0
  obtain ⟨r,rp,rz⟩:=Metric.isOpen_iff.mp Uo z zu
  obtain ⟨h,hp,small⟩:=Metric.continuousAt_iff.mp (lc.continuousAt (Uo.mem_nhds zu)) ε ep
  let s:=min r h
  have sp:0<s:=lt_min rp hp
  let f:=c30rTod5ActualFiniteAngularFoot
  have fc:Continuous f:=(continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  let O:=a.source ∩ (fun q=>dist (f (a q)) z) ⁻¹' Iio (s/2)
  have cdist:Continuous (fun x:V=>dist x z):=continuous_id.dist continuous_const
  have cc:ContinuousOn (fun q=>dist (f (a q)) z) a.source:=
    cdist.comp_continuousOn (fc.comp_continuousOn a.continuousOn)
  have Oc:IsOpen O:=cc.isOpen_inter_preimage a.open_source isOpen_Iio
  have oy:y∈O:=⟨ya,by
    change dist z z<s/2
    rw [dist_self]
    exact half_pos sp⟩
  let δ:=s/(2*(1+Real.exp b*‖endUnitAxis 0‖))
  have pos:0≤Real.exp b*‖endUnitAxis 0‖:=mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have δp:0<δ:=div_pos sp (mul_pos (by norm_num) (by linarith only [pos]))
  refine ⟨O,Oc,oy,δ,δp,?_⟩
  intro d dt dy dr
  have rt:0<Real.exp (-d.1):=Real.exp_pos _
  have ht:=tb d dt dy.1
  have hcosh:Real.cosh (t d)≤Real.exp b:=by
    rw [Real.cosh_eq]
    have one:Real.exp (t d)≤Real.exp b:=Real.exp_le_exp.mpr (abs_le.mp ht).2
    have two:Real.exp (-(t d))≤Real.exp b:=Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).1])
    linarith only [one,two]
  have hρ:0≤Real.exp (-d.1)*Real.cosh (t d):=mul_nonneg rt.le (Real.cosh_pos _).le
  have rad:‖(Real.exp (-d.1)*Real.cosh (t d)) • endUnitAxis 0‖<s/2:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcosh rt.le) (norm_nonneg _))
    have bdr:(Real.exp (-d.1))*(2*(1+Real.exp b*‖endUnitAxis 0‖))<s:=
      (lt_div_iff₀ (mul_pos (by norm_num) (by linarith only [pos]))).mp dr
    have add:0≤Real.exp (-d.1):=rt.le
    nlinarith only [bdr,add]
  have near:dist (F d) z<s:=by
    change dist ((Real.exp (-d.1)*Real.cosh (t d)) • endUnitAxis 0 + f (a (ζ d))) z<s
    rw [dist_eq_norm,add_sub_assoc]
    exact (norm_add_le _ _).trans_lt (by
      have p:=dy.2
      change dist (f (a (ζ d))) z<s/2 at p
      rw [dist_eq_norm] at p
      linarith only [rad,p])
  have ru:F d∈U:=rz (mem_ball.mpr (near.trans_le (min_le_left _ _)))
  have sk:dist (L (F d)) (L z)<ε:=small (near.trans_le (min_le_right _ _))
  rw [lz,Real.dist_eq,sub_zero] at sk
  rw [read d dt dy.1 ru]
  exact sk

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_smooth_finite_old_graph_and_its_exact_positive_lapse_read_pay_the_uniform_small_lapse_in_its_own_angular_neighborhood


namespace EMClassification.Tod4
open Set Metric Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The physical co-rotating angular reader may depend on the radius
and on the actual old height. A finite cover of the same compact
angular body nonetheless gives a single sufficiently deep tail.
This compares lapse on the original orbit, not on a second charted
graph or in a fictitious opposite part of the DOC. -/
theorem c30rTod5_the_true_local_regular_finite_lapse_readings_well_inside_their_own_angular_rooms_are_uniform_on_the_complete_original_logarithmic_end
    {Q C:Type*}[TopologicalSpace Q][TopologicalSpace C][CompactSpace C]
    (e:OpenPartialHomeomorph Q (ℝ×C))(ζ:ℝ×C→C)(N:Q→ℝ)
    (loc:∀ε>0,∀y:C,∃O:Set C,IsOpen O ∧ y∈O ∧ ∃δ>0,
      ∀p∈e.target, ζ p∈O→Real.exp (-p.1)<δ→|N (e.symm p)|<ε):
    ∀ε>0,∃d:ℝ,∀q∈e.source,d<(e q).1→|N q|<ε:=by
  classical
  intro ε ep
  choose O oo mm δ δp b using loc ε ep
  obtain ⟨s,sub⟩:=isCompact_univ.elim_finite_subcover O oo (by
    intro y hy
    exact mem_iUnion.mpr ⟨y,mm y⟩)
  have small(s:Finset C):∃r>0,∀y∈s,r≤δ y:=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,one_pos,by simp⟩
    | insert a s _ ih=>
      obtain ⟨r,rp,rr⟩:=ih
      refine ⟨min (δ a) r,lt_min (δp a) rp,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with h|h
      · rw [h]
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (rr y h)
  obtain ⟨r,rp,rr⟩:=small s
  refine ⟨-Real.log r,?_⟩
  intro q hq h
  let y:=ζ (e q)
  obtain ⟨k,hk⟩:=mem_iUnion.mp (sub (mem_univ y))
  obtain ⟨ks,ky⟩:=mem_iUnion.mp hk
  have exp:Real.exp (-(e q).1)<r:=by
    have H:-(e q).1<Real.log r:=by simpa only [neg_neg] using neg_lt_neg h
    exact (Real.exp_lt_exp.mpr H).trans_eq (Real.exp_log rp)
  have z:=b k (e q) (e.map_source hq) ky (exp.trans_le (rr k ks))
  rwa [e.left_inv hq] at z

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_local_regular_finite_lapse_readings_well_inside_their_own_angular_rooms_are_uniform_on_the_complete_original_logarithmic_end
