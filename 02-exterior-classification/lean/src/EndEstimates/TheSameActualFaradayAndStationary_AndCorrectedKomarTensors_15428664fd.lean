import C30RTod6TheActualLocalDifferentialAlgebraOfTheChargedEndFieldsHasUniformSpatialJetsOnEveryGenuineCompactRegularRange
import C30RSeatEndsInEveryTruePositiveRescaledEndRoomTheSameOriginalHodgeMarkAndGenuineStationaryVelocityReadBothLiteralMaxwellCorrectedKomarTensorsOnAllAngularAndNormalColumnsR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.Recovery Tod3.StationaryRicci
open scoped Topology ContDiff Matrix BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
namespace C30RTod6EndFieldJets
variable {ι X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l:Filter ι} {U K:Set X}

theorem constants (a:ι→ℝ)(b:ℝ)(bp:0≤b)(bd:∀t,|a t|≤b):
    C30RTod6EndFieldJets l U K (fun t _=>a t) := by
  refine ⟨fun _=>contDiffOn_const,?_⟩
  intro n
  refine ⟨b,bp,Eventually.of_forall (fun t x _=>?_)⟩
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using bd t
  | succ n => simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero];exact bp

theorem sum {J:Type*}(S:Finset J)(f:J→ι→X→ℝ)(ou:IsOpen U)(ku:K⊆U)
    (p:∀j∈S,C30RTod6EndFieldJets l U K (f j)):
    C30RTod6EndFieldJets l U K (fun t x=>∑j∈S,f j t x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (constants (l:=l) (U:=U) (K:=K) (fun _=>0) 0 le_rfl (by simp))
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (p a (Finset.mem_insert_self _ _)).add (ih (fun j hj=>p j (Finset.mem_insert_of_mem hj))) ou ku

private theorem componentBoundOR (k:ℕ)(G:X→Mat)(x:X)(sm:ContDiffAt ℝ ∞ G x)(B:ℝ)(bp:0≤B)
    (bounds:∀i j:Ix4,‖iteratedFDeriv ℝ k (fun z=>G z i j) x‖≤B):
    ‖iteratedFDeriv ℝ k G x‖≤B:=by
  let row(i:Ix4):Mat→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj i
  let col(j:Ix4):(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
  apply (iteratedFDeriv ℝ k G x).opNorm_le_bound bp
  intro v
  apply (Matrix.norm_le_iff (mul_nonneg bp (Finset.prod_nonneg (fun i _=>norm_nonneg (v i))))).2
  intro i j
  have rd:=((col j).comp (row i)).iteratedFDeriv_comp_left sm (by simp : (k:ℕ∞ω)≤∞)
  have same:=congrArg (fun T:ContinuousMultilinearMap ℝ (fun _:Fin k=>X) ℝ=>T v) rd
  change iteratedFDeriv ℝ k (fun z=>G z i j) x v=iteratedFDeriv ℝ k G x v i j at same
  rw [←same]
  exact (iteratedFDeriv ℝ k (fun z=>G z i j) x).le_of_opNorm_le (bounds i j) v

theorem matrix {f:ι→X→Mat}(ou:IsOpen U)(ku:K⊆U)
    (h:∀i j:Ix4,C30RTod6EndFieldJets l U K (fun t x=>f t x i j)):
    C30RTod6EndFieldJets l U K f:=by
  classical
  have sm(t:ι):ContDiffOn ℝ ∞ (f t) U:=
     contDiffOn_pi.mpr (fun i=>contDiffOn_pi.mpr (fun j=>(h i j).1 t))
  refine ⟨sm,?_⟩
  intro n
  choose b bp hb using fun i j=>(h i j).2 n
  let B:=∑i,∑j,b i j
  have p:0≤B:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>bp i j))
  have all:∀ᶠt in l,∀i j:Ix4,∀x∈K,‖iteratedFDeriv ℝ n (fun y=>f t y i j) x‖≤b i j:=
    Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (hb i))
  refine ⟨B,p,?_⟩
  filter_upwards [all] with t hh x hx
  apply componentBoundOR n (f t) x ((sm t).contDiffAt (ou.mem_nhds (ku hx))) B p
  exact fun i j=>(hh i j x hx).trans ((Finset.single_le_sum (fun j _=>bp i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>bp i j)) (Finset.mem_univ i)))

private def unsignedOR (i j:Ix4)(p:Mat×Mat):ℝ:=
 (Real.sqrt (-p.1.det)/2)*(∑a:Ix4,∑b:Ix4,leviCivita i j a b*(∑c:Ix4,∑d:Ix4,(p.1⁻¹) a c*(p.1⁻¹) b d*p.2 c d))
private theorem unsignedSmoothOR (i j:Ix4):
    ContDiffOn ℝ ∞ (unsignedOR i j) {p:Mat×Mat | p.1.det<0}:=by
  let O: Set (Mat×Mat):={p | p.1.det<0}
  let row(i:Ix4):Mat→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj i
  let col(j:Ix4):(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
  have a(i j:Ix4):ContDiffOn ℝ ∞ (fun p:Mat×Mat=>p.1 i j) O:=
    (((col j).comp (row i)).contDiff.comp contDiff_fst).contDiffOn
  have b(i j:Ix4):ContDiffOn ℝ ∞ (fun p:Mat×Mat=>p.2 i j) O:=
    (((col j).comp (row i)).contDiff.comp contDiff_snd).contDiffOn
  have I₀:=actualMatrix_inverse_coefficient_contDiffOn O (fun p:Mat×Mat=>p.1) a
     (fun p (hp:p.1.det<0)=>hp.ne)
  have det:=actualMatrix_det_contDiffOn O (fun p:Mat×Mat=>p.1) a
  have sq:=det.neg.sqrt (fun p (hp:p.1.det<0)=>neg_ne_zero.mpr hp.ne)
  apply (sq.div_const 2).mul
  apply ContDiffOn.sum;intro r _
  apply ContDiffOn.sum;intro s _
  apply contDiffOn_const.mul
  apply ContDiffOn.sum;intro c _
  apply ContDiffOn.sum;intro d _
  exact ((I₀ r c).mul (I₀ s d)).mul (b c d)

theorem realHodge (U K:Set E)(ou:IsOpen U)(ku:K⊆U)(g f:ι→Cov2)
    (gs:∀i j:Ix4,C30RTod6EndFieldJets l U K (fun t x=>g t x i j))
    (fs:∀i j:Ix4,C30RTod6EndFieldJets l U K (fun t x=>f t x i j))
    (ν:ℝ)(νp:0<ν)(guard:∀t x,x∈U→(g t x).det≤ -ν)
    (s:ι→ℝ)(hand:∀t,s t=1 ∨ s t= -1)(i j:Ix4):
    C30RTod6EndFieldJets l U K (fun t x=>writtenFixedHodge (g t) (f t) (s t) x i j):=by
  let D:=fun t x=>(g t x,f t x)
  have book:C30RTod6EndFieldJets l U K D:=(matrix ou ku gs).pair (matrix ou ku fs) ou ku
  obtain ⟨b,bp,hb⟩:=book.2 0
  let room:Set (Mat×Mat):={p | p.1.det<0}
  let cap:Set (Mat×Mat):=closedBall 0 b ∩ {p | p.1.det≤ -ν}
  have dc:Continuous (fun p:Mat×Mat=>p.1.det):=by
    let row(i:Ix4):Mat→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj i
    let col(j:Ix4):(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
    apply continuousOn_univ.mp
    exact (actualMatrix_det_contDiffOn univ (fun p:Mat×Mat=>p.1)
      (fun i j=>(((col j).comp (row i)).contDiff.comp contDiff_fst).contDiffOn)).continuousOn
  have ro:IsOpen room:=isOpen_lt dc continuous_const
  have cc:IsCompact cap:=(isCompact_closedBall _ _).inter_right (isClosed_le dc continuous_const)
  have into:cap⊆room:=fun _ hp=>hp.2.trans_lt (neg_lt_zero.mpr νp)
  have m(t):MapsTo (D t) U room:=fun x hx=>(guard t x hx).trans_lt (neg_lt_zero.mpr νp)
  have live:∀ᶠt in l,MapsTo (D t) K cap:=by
    filter_upwards [hb] with t h x hx
    exact ⟨by simpa only [norm_iteratedFDeriv_zero,mem_closedBall,dist_zero_right] using h x hx,guard t x (ku hx)⟩
  have plus:=book.read ou ku (unsignedOR i j) room cap ro cc into (unsignedSmoothOR i j) m live
  have ab:∀t,|s t|≤1:=by intro t;rcases hand t with h|h <;> simp [h]
  exact (constants (l:=l) (U:=U) (K:=K) s 1 zero_le_one ab).mul plus ou ku

end C30RTod6EndFieldJets

/-- Both corrected tensors below are the actual fields of this very
spacetime writer.  The sign is fixed on a connected event room, and may
vary between scales; no inverse of the Killing lapse occurs. -/
theorem c30rTod6_the_original_two_oriented_Maxwell_and_corrected_Komar_pairs_in_a_true_charged_room_have_every_spatial_jet_from_the_fields_of_the_same_writer
 {ι M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(a b:M→ℝ)(l:Filter ι)
 (U K:Set E)(ou:IsOpen U)(conn:IsPreconnected U)(p:E)(hp:p∈U)(ku:K⊆U)
 (X:ι→E→M)(V:ι→E→E)
 (sm:∀t,ContMDiffOn STModel STModel ∞ (X t) U)(live:∀t,MapsTo (X t) U H.outside)
 (vs:∀t,ContDiffOn ℝ ∞ (V t) U)
 (push:∀t x,x∈U→mfderiv STModel STModel (X t) x (V t x)=H.T (X t x)):
 let g:=fun t=>restMassActualNativeSpacetimeTensorPull (X t) H.g
 let f:=fun t=>restMassActualNativeSpacetimeTensorPull (X t) H.F
 ∀(ν:ℝ),0<ν→(∀t x,x∈U→(g t x).det≤ -ν)→
 (∀i j:Ix4,C30RTod6EndFieldJets l U K (fun t z=>g t z i j))→
 (∀i j:Ix4,C30RTod6EndFieldJets l U K (fun t z=>f t z i j))→
 (∀i:Ix4,C30RTod6EndFieldJets l U K (fun t z=>V t z i))→
 C30RTod6EndFieldJets l U K (fun t=>a∘X t)→C30RTod6EndFieldJets l U K (fun t=>b∘X t)→
 let pull:=fun (Q:MetricField M) (t:ι)=>restMassActualNativeSpacetimeTensorPull (X t) Q
 ∀i j:Ix4,
 C30RTod6EndFieldJets l U K (fun t z=>pull (actualOrientedDual o H.g H.F) t z i j) ∧
 C30RTod6EndFieldJets l U K (fun t z=>pull (actualExteriorOne (fun p=>H.g p (H.T p))) t z i j) ∧
 C30RTod6EndFieldJets l U K (fun t z=>pull (actualOrientedDual o H.g (actualExteriorOne (fun p=>H.g p (H.T p)) )) t z i j) ∧
 C30RTod6EndFieldJets l U K (fun t z=>pull (knActualPhysicalCorrectedRealTwo H o a b) t z i j) ∧
 C30RTod6EndFieldJets l U K (fun t z=>pull (actualCorrectedTwistTwo H o a b) t z i j):=by
  classical
  intro g f ν νp guard gs fs vt aa bb pull
  choose s sign eqK eqF eqT eqR eqI using fun t=>
    C30RSeatEnds.the_same_genuine_material_room_reads_both_components_of_the_original_Maxwell_corrected_Komar_tensor_on_every_pair_using_one_physical_Hodge_sign
      H o a b (X t) U ou conn p hp (sm t) (live t) (V t) (vs t) (push t)
        (fun x hx=>(guard t x hx).trans_lt (neg_lt_zero.mpr νp))
  let K₂:=fun t=>writtenKillingTwo (g t) (V t)
  have low(j:Ix4):C30RTod6EndFieldJets l U K (fun t z=>writtenKillingOne (g t) (V t) z j):=by
    let term:=fun (i:Ix4) k (t:ι)(z:E)=> g t z i k * (V t z i * (eAxis j) k)
    have tm(i k:Ix4):C30RTod6EndFieldJets l U K (term i k):=
      (gs i k).mul ((vt i).mul (C30RTod6EndFieldJets.constants (fun _:ι=>(eAxis j) k) |(eAxis j) k| (abs_nonneg _) (fun _=>le_rfl)) ou ku) ou ku
    have su:=C30RTod6EndFieldJets.sum Finset.univ (fun i t z=>∑k:Ix4,term i k t z) ou ku
      (fun i _=>C30RTod6EndFieldJets.sum Finset.univ (term i) ou ku (fun k _=>tm i k))
    exact su.eqOn ou ku (fun t z _=>chartB_eval (g t) z (V t z) (eAxis j))
  have kd(i j:Ix4):C30RTod6EndFieldJets l U K (fun t z=>K₂ t z i j):=
    ((low j).coordDeriv ou ku (eAxis i)).sub ((low i).coordDeriv ou ku (eAxis j)) ou ku
  have sf:=C30RTod6EndFieldJets.realHodge U K ou ku g f gs fs ν νp guard s sign
  have sk:=C30RTod6EndFieldJets.realHodge U K ou ku g K₂ gs kd ν νp guard s sign
  have two:C30RTod6EndFieldJets l U K (fun _ _=>(2:ℝ)):=C30RTod6EndFieldJets.constants _ 2 (by norm_num) (by norm_num)
  intro i j
  refine ⟨(sf i j).eqOn ou ku (fun t z hz=>congrFun (congrFun (eqF t hz).symm i) j),
     (kd i j).eqOn ou ku (fun t z hz=>congrFun (congrFun (eqK t hz).symm i) j),
     (sk i j).eqOn ou ku (fun t z hz=>congrFun (congrFun (eqT t hz).symm i) j),?_,?_⟩
  · have P:=(kd i j).sub (two.mul ((aa.mul (fs i j) ou ku).add (bb.mul (sf i j) ou ku) ou ku) ou ku) ou ku
    exact P.eqOn ou ku (fun t z hz=>congrFun (congrFun (eqR t hz).symm i) j)
  · have P:=(sk i j).sub (two.mul ((aa.mul (sf i j) ou ku).sub (bb.mul (fs i j) ou ku) ou ku) ou ku) ou ku
    exact P.eqOn ou ku (fun t z hz=>congrFun (congrFun (eqI t hz).symm i) j)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod6EndFieldJets.realHodge
#print axioms EMClassification.Tod4.c30rTod6_the_original_two_oriented_Maxwell_and_corrected_Komar_pairs_in_a_true_charged_room_have_every_spatial_jet_from_the_fields_of_the_same_writer
