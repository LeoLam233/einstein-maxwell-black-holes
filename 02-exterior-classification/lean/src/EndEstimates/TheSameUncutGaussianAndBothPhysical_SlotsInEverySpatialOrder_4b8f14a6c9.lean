import C30RTod6TheActualTwoHorizontalMaxwellPairsAndTheCurvatureAndShiftHaveAllJetsFromTheirOwnMeasuredErnstAndRankInputs
import C30RSeatSpin.OriginalPhysicalTheSameSignedFaradayAndKomarRoomProducesItsLiteralPhaseAndBothADMCorrectedInputsR4

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.Recovery Tod3.StationaryRicci Tod3.C30RSeatFlux
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V₃" => SpaceModel

namespace C30RTod6EndFieldJets
theorem trueContraction {ι X:Type*} [NormedAddCommGroup X][NormedSpace ℝ X]
    {l:Filter ι}{O K:Set X}(op:IsOpen O)(ko:K⊆O)
    (g:ι→X→Matrix Ix4 Ix4 ℝ)(v w:ι→X→E)
    (gs:∀i j:Ix4,C30RTod6EndFieldJets l O K (fun t x=>g t x i j))
    (vs:∀i:Ix4,C30RTod6EndFieldJets l O K (fun t x=>v t x i))
    (ws:∀i:Ix4,C30RTod6EndFieldJets l O K (fun t x=>w t x i)):
    C30RTod6EndFieldJets l O K (fun t x=>chartB (fun _=>g t x) 0 (v t x) (w t x)):=by
  let term:=fun (i j:Ix4) t x=>g t x i j*(v t x i*w t x j)
  have a i j:C30RTod6EndFieldJets l O K (term i j):=(gs i j).mul ((vs i).mul (ws j) op ko) op ko
  have su:=C30RTod6EndFieldJets.sum Finset.univ (fun i t x=>∑j:Ix4,term i j t x) op ko
     (fun i _=>C30RTod6EndFieldJets.sum Finset.univ (term i) op ko (fun j _=>a i j))
  exact su.eqOn op ko (fun t x _=>chartB_eval (fun _=>g t x) 0 (v t x) (w t x))
end C30RTod6EndFieldJets

variable {M S:Type*} [TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The original Maxwell and Killing slots, not a second set of arbitrarily
assigned smooth fields, are the ones read upon the rank-projected columns. -/
theorem c30rTod6_the_true_Ernst_scalars_and_four_corrected_original_fields_on_the_actual_rank_projected_moving_tangents_have_bounded_jets_of_every_spatial_order
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)(θ:ℝ)
    {ι:Type*}(l:Filter ι)(O K:Set V₃)(op:IsOpen O)(ko:K⊆O)
    (X:ι→E→M)(z:ι→V₃→E)(T:ι→V₃→E)(v w:ι→V₃→E):
    let m:=fun t y=>X t (z t y)
    let J:=fun t y=>mfderiv STModel STModel (X t) (z t y)
    let t₀:=fun t y=>N.a⁻¹ • H.T (m t y)
    let U:=fun t y=>(1-knActualRawPhysicalMarkedErnst H N (m t y))/2
    let φ:=fun t y=>Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H N (m t y)
    let q:=fun t y=>1+H.g (m t y) (t₀ t y) (t₀ t y)
    let leg:=fun t y=>H.g (m t y) (t₀ t y) (J t y (v t y))
    let R:=fun t y=>knActualPhysicalClockFreeHorizontalFaceRank (H.g (m t y)) (t₀ t y)
    let f:=fun (i:Ix4) t y=>actualSameFinalOriginalFourPhysicalFormSlots H N θ (m t y) i
       (R t y (J t y (v t y))) (R t y (J t y (w t y)))
    let raw:Ix4→MetricField M:= ![H.F,actualOrientedDual N.orientation H.g H.F,actualOriginalKillingTensor H,
        actualOrientedDual N.orientation H.g (actualOriginalKillingTensor H)]
    (∀t y,y∈O→m t y∈H.outside ∧ J t y (T t y)=t₀ t y ∧ (1:ℝ)/4≤(U t y).re ∧ (1:ℝ)/2≤q t y)→
    (∀a:Ix4,C30RTod6EndFieldJets l O K (fun t y=>T t y a))→
    (∀a:Ix4,C30RTod6EndFieldJets l O K (fun t y=>v t y a))→
    (∀a:Ix4,C30RTod6EndFieldJets l O K (fun t y=>w t y a))→
    (∀F:MetricField M,F=H.g ∨ (∃i,F=raw i)→∀a b:Ix4,C30RTod6EndFieldJets l O K
       (fun t y=>restMassActualNativeSpacetimeTensorPull (X t) F (z t y) a b))→
    C30RTod6EndFieldJets l O K (fun t y=>N.electric (m t y))→
    C30RTod6EndFieldJets l O K (fun t y=>N.magnetic (m t y))→
    C30RTod6EndFieldJets l O K (fun t y=>N.twist (m t y))→
    C30RTod6EndFieldJets l O K U ∧ C30RTod6EndFieldJets l O K φ ∧ C30RTod6EndFieldJets l O K q ∧
      C30RTod6EndFieldJets l O K leg ∧ ∀i,C30RTod6EndFieldJets l O K (f i):=by
  intro m J t₀ U φ q leg R f raw live ts vs ws form es bs ps
  let jet:=fun (g:ι→V₃→ℝ)=>C30RTod6EndFieldJets l O K g
  have ct(c:ℝ):jet (fun _ _=>c):=C30RTod6EndFieldJets.constants (fun _:ι=>c) |c| (abs_nonneg _) (fun _=>le_rfl)
  have pair(F:MetricField M)(hf:F=H.g ∨ (∃i,F=raw i))(a b:ι→V₃→E)
      (as:∀i:Ix4,jet (fun t y=>a t y i))(bs':∀i:Ix4,jet (fun t y=>b t y i)):
      jet (fun t y=> F (m t y) (J t y (a t y)) (J t y (b t y))):=by
    have hh:=C30RTod6EndFieldJets.trueContraction op ko (fun t y=>restMassActualNativeSpacetimeTensorPull (X t) F (z t y)) a b (form F hf) as bs'
    apply hh.eqOn op ko
    intro t y _
    exact (c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent
      (X t) F (z t y) (a t y) (b t y)).symm
  have gt(a:ι→V₃→E)(as:∀i:Ix4,jet (fun t y=>a t y i)):
      jet (fun t y=>H.g (m t y) (t₀ t y) (J t y (a t y))):=by
    apply (pair H.g (Or.inl rfl) T a ts as).eqOn op ko
    intro t y hy
    dsimp only
    rw [(live t y hy).2.1]
  have tt:jet (fun t y=>H.g (m t y) (t₀ t y) (t₀ t y)):=by
    apply (gt T ts).eqOn op ko
    intro t y hy
    dsimp only
    rw [(live t y hy).2.1]
  have qs:C30RTod6EndFieldJets l O K q:=(ct 1).add tt op ko
  have qi:=qs.realGuardedInverse op ko (1/2) (by norm_num) (fun t y hy=>(live t y hy).2.2.2)
  have us:C30RTod6EndFieldJets l O K U:=by
    let re:=fun t y=>(1+H.g (m t y) (t₀ t y) (t₀ t y)+(N.electric (m t y))^2+(N.magnetic (m t y))^2)/2
    let im:=fun t y=> -(N.twist (m t y))/2
    have realJ:jet re:=by
      have sum:=((qs.add (es.mul es op ko) op ko).add (bs.mul bs op ko) op ko)
      have half:ContDiff ℝ ∞ (fun x:ℝ=>x/2):=contDiff_id.div_const _
      dsimp only [jet,re]
      simpa only [q,pow_two,Function.comp_def] using sum.readAll op ko _ half
    have imagJ:jet im:=ps.readAll op ko (fun x:ℝ=> -x/2) (contDiff_id.neg.div_const _)
    apply (realJ.complexOfRows imagJ op ko).eqOn op ko
    intro t y _
    apply Complex.ext <;> simp [U,re,im,knActualRawPhysicalMarkedErnst,t₀,one,pow_two,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring
  have phs:C30RTod6EndFieldJets l O K φ:=by
    have ph₀:ContDiff ℝ ∞ (fun u:ℂ=>Complex.mk (Real.cos θ) (Real.sin θ)*u):=contDiff_const.mul contDiff_id
    apply ((es.complexOfRows bs op ko).readAll op ko _ ph₀).eqOn op ko
    intro t y _
    simp [φ,knActualOriginalCoulombPotentialAt,one]
  let pr:=fun (a:ι→V₃→E) t y=>a t y + ((-(q t y)⁻¹)*H.g (m t y) (t₀ t y) (J t y (a t y))) • T t y
  have proj(a:ι→V₃→E)(as:∀i:Ix4,jet (fun t y=>a t y i)):
      ∀i:Ix4,jet (fun t y=>pr a t y i):=by
    have negInv:=qi.readAll op ko (fun x:ℝ=> -x) contDiff_id.neg
    intro i
    exact (as i).add ((negInv.mul (gt a as) op ko).mul (ts i) op ko) op ko
  have writeR(a:ι→V₃→E)(t:ι)(y:V₃)(hy:y∈O): J t y (pr a t y)=R t y (J t y (a t y)):=by
    let c := (-(q t y)⁻¹)*H.g (m t y) (t₀ t y) (J t y (a t y))
    change J t y (a t y + c • T t y)=J t y (a t y)+ c • t₀ t y
    rw [map_add,map_smul,(live t y hy).2.1]
  let component:=fun (i:Ix4) t y=>raw i (m t y) (R t y (J t y (v t y))) (R t y (J t y (w t y)))
  have cj(i:Ix4):jet (component i):=by
    apply (pair (raw i) (Or.inr ⟨i,rfl⟩) (pr v) (pr w) (proj v vs) (proj w ws)).eqOn op ko
    intro t y hy
    dsimp only
    rw [writeR v t y hy,writeR w t y hy]
  let c:=fun i t y=>actualFiniteSignedPhaseAndADMCorrectedInputs (fun a=>raw a (m t y)) N.a⁻¹ θ
       (N.electric (m t y)) (N.magnetic (m t y)) i (R t y (J t y (v t y))) (R t y (J t y (w t y)))
  have cm(i:Ix4):jet (c i):=by
    fin_cases i
    · exact ((ct (Real.cos θ)).mul (cj 0) op ko).add ((ct (-Real.sin θ)).mul (cj 1) op ko) op ko
    · exact ((ct (Real.sin θ)).mul (cj 0) op ko).add ((ct (Real.cos θ)).mul (cj 1) op ko) op ko
    · exact (ct N.a⁻¹).mul ((cj 2).sub ((ct 2).mul ((es.mul (cj 0) op ko).add (bs.mul (cj 1) op ko) op ko) op ko) op ko) op ko
    · exact (ct N.a⁻¹).mul ((cj 3).sub ((ct 2).mul ((es.mul (cj 1) op ko).sub (bs.mul (cj 0) op ko) op ko) op ko) op ko) op ko
  refine ⟨us,phs,qs,gt v vs,?_⟩
  intro i
  apply (cm i).eqOn op ko
  intro t y hy
  let x:=m t y
  have idn:=the_same_signed_room_of_the_original_end_has_the_true_rotated_and_ADM_corrected_four_finite_Dirac_inputs
    H N θ univ univ (fun _=>x) (fun _=>ContinuousLinearMap.id ℝ E) (fun a _=>raw a x)
    (fun _=>N.electric x) (fun _=>N.magnetic x) (fun _=>contDiffOn_const) contDiffOn_const contDiffOn_const
    (fun _ _=>(live t y hy).1) (fun _ _=>⟨rfl,rfl⟩) (by intro y₀ _ k α β; fin_cases k <;> rfl)
  exact (idn.2 0 ⟨mem_univ _,mem_univ _⟩ i (R t y (J t y (v t y))) (R t y (J t y (w t y)))).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod6EndFieldJets.trueContraction
#print axioms EMClassification.Tod4.c30rTod6_the_true_Ernst_scalars_and_four_corrected_original_fields_on_the_actual_rank_projected_moving_tangents_have_bounded_jets_of_every_spatial_order
