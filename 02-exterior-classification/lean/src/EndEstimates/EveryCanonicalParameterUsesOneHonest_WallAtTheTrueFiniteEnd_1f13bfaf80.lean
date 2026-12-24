import C30RTod6TheSameAllParameterGenuineFiniteBoxForcesTheOriginalKillingNormStrictlyBelowOneAndItsActualNativeLorentzFrame

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Tpar" => (Icc (0:ℝ) 1)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem tod6_small_finite_sum_continuous_at {Y I:Type*} [TopologicalSpace Y]
 (u:Finset I) {f:I→Y→ℝ} {q:Y} (h:∀i∈u,ContinuousAt (f i) q):
 ContinuousAt (fun y=>u.sum (fun i=>f i y)) q:=by
 classical
 induction u using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using (continuousAt_const:ContinuousAt (fun _:Y=>(0:ℝ)) q)
 | @insert i u hi ih =>
   have hc:=h i (Finset.mem_insert_self i u)
   have ht:=ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
   simpa only [Finset.sum_insert hi,Pi.add_def] using hc.add ht

/-- The parameter interval is a real compact space in its own topology. A
single spatial buffer works for *every* parameter, including its endpoints.
We take an ordinary open set in (closed interval) × spacetime, with its
actual inverse matrix and actual wall, and use the tube lemma once. -/
private theorem tod6_one_open_space_for_the_true_clock_and_determinant_of_a_compact_interval
 (G:ℝ→Cov2)(φ:E→ℝ)(U Z:Set E)(uo:IsOpen U)(zc:IsCompact Z)(zu:Z⊆U)
 (phi:ContDiffOn ℝ ∞ φ U)
 (cont:∀q:Tpar×E,q.2∈U→∀i j:Ix4,ContinuousAt (fun w:Tpar×E=>G w.1.1 w.2 i j) q)
 (box:∀s∈Tpar,∀z∈Z,IsUnit (G s z).det ∧ 0<graphActualClockSquare (G s) φ z):
 ∃W:Opens E,Z⊆W ∧ (W:Set E)⊆U ∧ ∀w∈W,∀s∈Tpar,IsUnit (G s w).det ∧ 0<graphActualClockSquare (G s) φ w:=by
 classical
 let V:Set (Tpar×E):={q|q.2∈U ∧ (G q.1.1 q.2).det≠0 ∧ 0<graphActualClockSquare (G q.1.1) φ q.2}
 have vo:IsOpen V:=by
  apply isOpen_iff_mem_nhds.mpr;intro q hq
  have qU:q.2∈U:=hq.1
  have cm:ContinuousAt (fun w:Tpar×E=>G w.1.1 w.2) q:=continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>cont q qU i j))
  have det:ContinuousAt (fun w:Tpar×E=>(G w.1.1 w.2).det) q:=continuous_id.matrix_det.continuousAt.comp cm
  have inv₀:ContinuousAt (Ring.inverse:ℝ→ℝ) (G q.1.1 q.2).det:=by
   have ie:(Ring.inverse:ℝ→ℝ)=(fun x:ℝ=>x⁻¹):=funext (fun x=>Ring.inverse_eq_inv x)
   rw [ie]
   exact continuousAt_inv₀ hq.2.1
  have inv:ContinuousAt (fun w:Tpar×E=>(G w.1.1 w.2)⁻¹) q:=by
   change ContinuousAt ((fun m:Matrix Ix4 Ix4 ℝ=>m⁻¹) ∘ (fun w:Tpar×E=>G w.1.1 w.2)) q
   exact (continuousAt_matrix_inv (G q.1.1 q.2) inv₀).comp (f:=fun w:Tpar×E=>G w.1.1 w.2) cm
  have iv(i j:Ix4):ContinuousAt (fun w:Tpar×E=>(G w.1.1 w.2)⁻¹ i j) q:=
   (continuousAt_pi.mp (continuousAt_pi.mp inv i) j)
  have df(i:Ix4):ContinuousAt (fun w:Tpar×E=>graphActualClockCovector φ w.2 i) q:=
   ((actualGraph_clock_covector_smooth_two φ q.2 ((phi.contDiffAt (uo.mem_nhds qU)).of_le (by simp)) i).continuousAt).comp continuous_snd.continuousAt
  have grad(i:Ix4):ContinuousAt (fun w:Tpar×E=>graphActualClockGradient (G w.1.1) φ w.2 i) q:=by
   change ContinuousAt (fun w:Tpar×E=>∑j:Ix4,(G w.1.1 w.2)⁻¹ i j*graphActualClockCovector φ w.2 j) q
   exact tod6_small_finite_sum_continuous_at _ (fun j _=>(iv i j).mul (df j))
  have clk:ContinuousAt (fun w:Tpar×E=>graphActualClockSquare (G w.1.1) φ w.2) q:=by
   unfold graphActualClockSquare
   exact (tod6_small_finite_sum_continuous_at _ (fun i _=>(df i).mul (grad i))).neg
  have a:∀ᶠ w:Tpar×E in 𝓝 q,w.2∈U:=continuous_snd.continuousAt (uo.mem_nhds qU)
  have b:∀ᶠ w:Tpar×E in 𝓝 q,(G w.1.1 w.2).det≠0:=det (isOpen_compl_singleton.mem_nhds (show (G q.1.1 q.2).det∈({0}ᶜ:Set ℝ) from hq.2.1))
  have c:∀ᶠ w:Tpar×E in 𝓝 q,0<graphActualClockSquare (G w.1.1) φ w.2:=clk (isOpen_Ioi.mem_nhds hq.2.2)
  exact a.and (b.and c)
 have prod:(univ:Set Tpar)×ˢZ⊆V:=by
  rintro ⟨s,z⟩ ⟨_,hz⟩
  exact ⟨zu hz,(box s.1 s.2 z hz).1.ne_zero,(box s.1 s.2 z hz).2⟩
 obtain ⟨I,W,_,wo,UI,ZW,inV⟩:=generalized_tube_lemma isCompact_univ zc vo prod
 have applyRoom (w:E)(hw:w∈W)(s:Tpar):(s,w)∈V:=inV ⟨UI (mem_univ _),hw⟩
 refine ⟨⟨W,wo⟩,ZW,fun w hw=>(applyRoom w hw ⟨0,by constructor <;> norm_num⟩).1,?_⟩
 intro w hw s hs
 have v:=applyRoom w hw ⟨s,hs⟩
 exact ⟨isUnit_iff_ne_zero.mpr v.2.1,v.2.2⟩

/-- A genuine finite end has, at each positive zoom scale, one open rectangle
for all s. Its metric is the true spacetime, its point belongs to the original
DOC, and both its temporal wall and Lorentz frame are produced rather than
installed as tests for the maximal graph. -/
def c30rTod6TheSameAllParameterTrueEndHasOneOpenLorentzAndClockRoom
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν:ℝ)(y:Ω)(B:ℝ):Prop:=
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr
 ∃ca>0,let A:=1+(2*B+2)/ca
 ∃d>0,∃a b C L:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 ∀ε∈Ioc (0:ℝ) d,
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 ∃W:Opens E,Z⊆W ∧ (∀z∈W,f z∈O ∧ 0<axisRead 1 z ∧ X (f z)∈H.outside ∧ c30rOriginalF H (X (f z))<1) ∧
 ∀s∈Tpar,let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
 (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G z i j) W) ∧
 EqOn G (c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (ε,y)) W ∧
 (∀z∈W,IsUnit (G z).det ∧ (G z).transpose=G z ∧ (∃F:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (F u) (F v)) ∧ 0<graphActualClockSquare G φ z) ∧
 (∀z∈Z,C30RLead14OriginalWeightedReserve G φ z a b C L)

def c30rTod6FixedOriginalTrueFiniteEndOpenGeometry
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν ε:ℝ)(y:Ω)(Z:Set E)(φ:E→ℝ):Prop:=
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 ∃W:Opens E,Z⊆W ∧ (∀z∈W,f z∈O ∧ 0<axisRead 1 z ∧ X (f z)∈H.outside ∧ c30rOriginalF H (X (f z))<1) ∧
 ∀s∈Tpar,let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
 (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G z i j) W) ∧
 EqOn G (c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (ε,y)) W ∧
 (∀z∈W,IsUnit (G z).det ∧ (G z).transpose=G z ∧ (∃F:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (F u) (F v)) ∧ 0<graphActualClockSquare G φ z)

/-- Fixed s, explicit four raw columns: no normalization equality for a giant
nested jet is required when taking ordinary spatial derivatives in the room. -/
private theorem tod6_the_raw_signed_slots_of_an_actual_zoom_are_smooth_on_its_written_open_set
 (g:Cov2)(O:Opens E)(κ μ ν ε:ℝ)(y:Ω)(W:Set E)
 (gs:∀p∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun w=>g w i j) p)
 (inside:∀z∈W,c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z∈O):
 ∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ (ε,y) z i j) W:=by
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • ψ z
 have ps:ContDiff ℝ ∞ ψ:=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 have fs:ContDiff ℝ ∞ f:=by
  have cv:ContDiff ℝ ∞ (fun _:E=>c30rTod5LiftArmScreen y):=contDiff_const
  have ce:ContDiff ℝ ∞ (fun _:E=>(ε:ℝ)):=contDiff_const
  exact cv.add (ce.smul ps)
 have J(k l:Ix4):ContDiff ℝ ∞ (fun z:E=>normalizedRindlerShapeJacobian ψ z k l):=by
  have col:ContDiff ℝ ∞ (fun z:E=>fderiv ℝ ψ z (eAxis l)):=(ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  exact (axisRead k).contDiff.comp col
 intro i j z hz
 have rr(k l:Ix4):ContDiffAt ℝ ∞ (fun w:E=>g (f w) k l) z:=by
  change ContDiffAt ℝ ∞ ((fun v:E=>g v k l) ∘ f) z
  have raw:ContDiffAt ℝ ∞ (fun v:E=>g v k l) (f z):=gs _ (inside z hz) k l
  exact raw.comp z fs.contDiffAt
 change ContDiffWithinAt ℝ ∞ (fun w:E=>∑k:Ix4,(∑l:Ix4,normalizedRindlerShapeJacobian ψ w l i*g (f w) l k)*normalizedRindlerShapeJacobian ψ w k j) W z
 exact (ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun l _=>(J l i).contDiffAt.mul (rr l k))).mul (J k j).contDiffAt)).contDiffWithinAt

/-- A useful fixed-input form: the same φ, Z and positive scale are preserved.
This permits a subsequent finite over-angle cover with common numerical costs. -/
theorem c30rTod6_each_fixed_actual_canonical_end_box_and_wall_with_positive_costs_for_every_parameter_admit_one_common_open_physical_room
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν ε:ℝ)(y:Ω)(Z:Set E)(φ:E→ℝ)
 (zc:IsCompact Z)(φr:ContDiffOn ℝ ∞ φ {z:E|0<axisRead 1 z})
 (sm:∀s∈Tpar,∀x∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x)):
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let U:=f ⁻¹' (O:Set E)∩{z:E|0<axisRead 1 z}
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
 let D:=fun s=>c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (ε,y)
 IsOpen U→Z⊆U→(∀z∈U,X (f z)∈H.outside)→(∀s∈Tpar,EqOn (G s) (D s) U)→
 (∀s∈Tpar,∀z∈Z,IsUnit (G s z).det ∧ 0<graphActualClockSquare (G s) φ z)→
 c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q X g O κ μ ν ε y Z φ:=by
 classical
 intro f U G D uo zu domain tab base
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 have phi:ContDiffOn ℝ ∞ φ U:=φr.mono (fun _ h=>h.2)
 have ps:ContDiff ℝ ∞ ψ:=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 have fc:Continuous f:=continuous_const.add (ps.continuous.const_smul ε)
 have cont(q:Tpar×E)(hq:q.2∈U)(i j:Ix4):ContinuousAt (fun w:Tpar×E=>G w.1.1 w.2 i j) q:=by
  let tr:Tpar×E→ℝ×E:=fun w=>(w.1.1,f w.2)
  have tc:Continuous tr:=(continuous_subtype_val.comp continuous_fst).prodMk (fc.comp continuous_snd)
  have ra(k l:Ix4):ContinuousAt (fun w:Tpar×E=>g w.1.1 (f w.2) k l) q:=
   (show ContinuousAt (fun r:ℝ×E=>g r.1 r.2 k l) (tr q) from
    (sm q.1.1 q.1.2 (f q.2) hq.1 k l).continuousAt).comp (f:=tr) tc.continuousAt
  have jc(k l:Ix4):Continuous (fun w:Tpar×E=>normalizedRindlerShapeJacobian ψ w.2 k l):=by
   have col:ContDiff ℝ ∞ (fun z:E=>fderiv ℝ ψ z (eAxis l)):=(ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
   exact (axisRead k).continuous.comp (col.continuous.comp continuous_snd)
  have cd:ContinuousAt (fun w:Tpar×E=>D w.1.1 w.2 i j) q:=by
   change ContinuousAt (fun w:Tpar×E=>∑k:Ix4,(∑l:Ix4,normalizedRindlerShapeJacobian ψ w.2 l i*g w.1.1 (f w.2) l k)*normalizedRindlerShapeJacobian ψ w.2 k j) q
   exact tod6_small_finite_sum_continuous_at _ (fun k _=>(tod6_small_finite_sum_continuous_at _ (fun l _=>(jc l i).continuousAt.mul (ra l k))).mul (jc k j).continuousAt)
  apply cd.congr_of_eventuallyEq
  have near:∀ᶠ w:Tpar×E in 𝓝 q,w.2∈U:=continuous_snd.continuousAt (uo.mem_nhds hq)
  exact near.mono (fun w hw=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) (tab w.1.1 w.1.2 hw))
 obtain ⟨W,zw,wu,both⟩:=tod6_one_open_space_for_the_true_clock_and_determinant_of_a_compact_interval G φ U Z uo zc zu phi cont base
 have good(z:E)(hz:z∈W):c30rOriginalF H (X (f z))<1 ∧ ∀s∈Tpar,(G s z).transpose=G s z ∧
  ∃I:E≃L[ℝ]E,∀u v,chartB (G s) z u v=graphMinkowskiPair (I u) (I v):=
  c30rTod6_the_nonzero_determinants_of_one_genuine_zoomed_end_pay_the_original_f_bound_and_its_four_true_native_Lorentz_columns_for_every_sharp_parameter Q X μ ν κ ε y z (fun s hs=>(both z hz s hs).1)
 refine ⟨W,zw,(fun z hz=>⟨(wu hz).1,(wu hz).2,domain z (wu hz),(good z hz).1⟩),?_⟩
 intro s hs G₀
 have gs(p:E)(hp:p∈O)(i j:Ix4):ContDiffAt ℝ ∞ (fun w=>g s w i j) p:=by
  let inc:E→ℝ×E:=fun w=>(s,w)
  have incS:ContDiff ℝ ∞ inc:=contDiff_const.prodMk contDiff_id
  exact (sm s hs p hp i j).comp p incS.contDiffAt
 have eq:EqOn (G s) (D s) W:=(tab s hs).mono wu
 have ds:=tod6_the_raw_signed_slots_of_an_actual_zoom_are_smooth_on_its_written_open_set (g s) O κ μ ν ε y (W:Set E) gs (fun z hz=>(wu hz).1)
 refine ⟨?_,eq,?_⟩
 · intro i j
   exact (ds i j).congr (fun z hz=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) (eq hz))
 · intro z hz
   exact ⟨(both z hz s hs).1,((good z hz).2 s hs).1,((good z hz).2 s hs).2,(both z hz s hs).2⟩

theorem c30rTod6_one_actual_positive_open_chamber_carries_the_whole_physical_canonical_metric_family_its_own_Lorentz_frames_and_the_same_temporal_wall_over_the_entire_closed_box
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν:ℝ)(y:Ω)(B:ℝ)(kp:0<κ)(bp:0≤B)
 (sm:∀s∈Tpar,∀x∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x))
 (closed:c30rTod6TrueCanonicalFamilyHasItsFixedPhysicalWeightedEndBox H Q X g O κ μ ν y B):
 c30rTod6TheSameAllParameterTrueEndHasOneOpenLorentzAndClockRoom H Q X g O κ μ ν y B:=by
 classical
 obtain ⟨ca,cp,d,dp,a,b,C₀,L,rp,ap,a0,b0,c0,lp,raw⟩:=closed
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr;let A:=1+(2*B+2)/ca
 refine ⟨ca,cp,d,dp,a,b,C₀,L,rp,ap,a0,b0,c0,lp,?_⟩
 intro φ Z ε he f
 obtain ⟨uo,zu,inD,tab⟩:=raw ε he
 have φr:ContDiffOn ℝ ∞ φ {z:E|0<axisRead 1 z}:=(c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components B cr ca bp (inv_pos.mpr (mul_pos (by norm_num) kp)) cp (eAxis 1) (by simp [axisRead,eAxis])).1
 have dg(s:ℝ)(hs:s∈Tpar)(z:E)(hz:z∈Z):
     let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
     IsUnit (G z).det ∧ 0<graphActualClockSquare G φ z:=by
  have rr:=(tab s hs).2 z hz;exact ⟨rr.1,lp.trans_le rr.2.hL⟩
 obtain ⟨W,zw,ev,v⟩:=c30rTod6_each_fixed_actual_canonical_end_box_and_wall_with_positive_costs_for_every_parameter_admit_one_common_open_physical_room H Q X g O κ μ ν ε y Z φ
  (c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots B R A) φr sm uo zu inD (fun s hs=>(tab s hs).1) dg
 refine ⟨W,zw,ev,?_⟩
 intro s hs G
 obtain ⟨smG,eqG,laws⟩:=v s hs
 exact ⟨smG,eqG,laws,fun z hz=>((tab s hs).2 z hz).2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_fixed_actual_canonical_end_box_and_wall_with_positive_costs_for_every_parameter_admit_one_common_open_physical_room
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_actual_positive_open_chamber_carries_the_whole_physical_canonical_metric_family_its_own_Lorentz_frames_and_the_same_temporal_wall_over_the_entire_closed_box
