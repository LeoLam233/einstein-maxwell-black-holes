import C30RTod5TheActualTwoWaySharpFillingPathsPayTheSameNormalizedGraphHeightWithoutOldTemporalityR3
import C30RLead14AngularScaleInvariantClock

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap MeasureTheory
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {B:Type*}[TopologicalSpace B][ChartedSpace SpaceModel B][IsManifold CutModel ∞ B]

set_option maxHeartbeats 0 in
/-- The genuine two-sided radial reserve, in each point's own
receiving chart of the same sharp metric, produces actual native
paths. Integrating the angle along the radius is essential: a
frozen angle times a long time would differentiate in the wrong
radial direction. No temporality on the rest of the filled spatial
manifold or alternative stationary metric is assumed. -/
theorem c30rTod5_the_two_native_radial_perturbations_of_one_actual_temporal_band_give_real_paths_with_the_same_integrated_angular_phase_at_every_starting_time
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (s₀:ℝ)(C:C30RTod5PhysicalFutureAffineColumn A F s₀)
    (hq:∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (Ξ:ℝ×ℝ→B)(O:Set (ℝ×ℝ))(Oo:IsOpen O)
    (domain:∀θ r,r∈Icc (0:ℝ) 1→(θ,r)∈O)
    (S:ContMDiffOn 𝓘(ℝ,ℝ×ℝ) CutModel 1 Ξ O)
    (speed:ℝ→ℝ)(speedC:Continuous speed)(ε:ℝ)(ep:0<ε)
    (pay:∀θ r,r∈Icc (0:ℝ) 1→∀h:ℝ,|h|≤ε→
      let x:=Ξ (θ,r)
      let J := mfderiv (𝓘(ℝ,ℝ×ℝ)) CutModel Ξ (θ,r)
      ∃p,x∈(A.chart p).source ∧
        let y:=A.chart p x
        let G:=(F.nativeSharp s₀).metricAt 0 p
        let z:=actualFillingNativeADMRead p y
        let K:=mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) x
        let v:=actualAxisRepack.symm ((1:ℝ),K ((-speed r) • J (1,0)+h • J (0,1)))
        let w:=actualAxisRepack.symm ((1:ℝ),C.v p y)
        chartB G z v v<0 ∧ chartB G z v w<0) :
    let k:=1+ε⁻¹
    0 < k ∧ ∀ (left right : ℝ), (left ∈ Icc (0 : ℝ) 1) → (right ∈ Icc (0 : ℝ) 1) →
      ∃ Δ : ℝ, ∀ τ θ : ℝ,
        C30RTod5TrueSharpFilledTimelikeChain A F s₀ C (τ, Ξ (θ,left)) (τ+k, Ξ (θ+Δ,right)) := by
  intro k
  have k0:0<k:=add_pos zero_lt_one (inv_pos.mpr ep)
  refine ⟨k0,?_⟩
  intro l r L R
  let d := r-l
  let ρ := fun s : ℝ=>l+s*d
  let a := fun s : ℝ=> -k*speed (ρ s)
  let P := fun s : ℝ=>∫ z in (0:ℝ)..s,a z
  have ρC : Continuous ρ := continuous_const.add (continuous_id.mul continuous_const)
  have aC : Continuous a := continuous_const.mul (speedC.comp ρC)
  have iD (s : ℝ) : HasDerivAt P (a s) s :=
    intervalIntegral.integral_hasDerivAt_right (aC.intervalIntegrable 0 s)
      (aC.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (by simp)) aC.continuousAt
  have rD (s : ℝ) : HasDerivAt ρ d s := by
    convert ((hasDerivAt_id' s).mul_const d).const_add l using 1 <;> simp
  have bounded (s : ℝ) (S : s∈Icc (0:ℝ) 1) : ρ s∈Icc (0:ℝ) 1 := by
    constructor
    · have x := mul_nonneg (sub_nonneg.mpr S.2) L.1
      have y := mul_nonneg S.1 R.1
      dsimp only [ρ,d]
      nlinarith only [x,y]
    · have x := mul_nonneg (sub_nonneg.mpr S.2) (sub_nonneg.mpr L.2)
      have y := mul_nonneg S.1 (sub_nonneg.mpr R.2)
      dsimp only [ρ,d]
      nlinarith only [x,y]
  have d1 : |d|≤1 := abs_le.mpr ⟨by dsimp only [d]; linarith only [L.2,R.1],
    by dsimp only [d]; linarith only [L.1,R.2]⟩
  have rk:ε*k≥1:=by
    change 1≤ε*(1+ε⁻¹)
    rw [mul_add,mul_one,mul_inv_cancel₀ ep.ne']
    linarith only [ep]
  have dw:|d/k|≤ε:=by
    rw [abs_div,abs_of_pos k0]
    exact (div_le_iff₀ k0).mpr (d1.trans rk)
  have path(τ θ:ℝ): C30RTod5TrueSharpFilledTimelikeChain A F s₀ C (τ,Ξ (θ,l)) (τ+k,Ξ (θ+P 1,r)):=by
    let t := fun s : ℝ=>τ+k*s
    let zeta := fun s : ℝ=>(θ+P s,ρ s)
    let x := Ξ∘zeta
    have zO (s : ℝ) (s0 : s∈Icc (0:ℝ) 1) : zeta s∈O := domain _ _ (bounded s s0)
    have tD (s : ℝ) : HasDerivAt t k s := by
      convert ((hasDerivAt_id' s).const_mul k).const_add τ using 1 <;> simp
    have zD (s : ℝ) : HasDerivAt zeta (a s,d) s := ((iD s).const_add θ).prodMk (rD s)
    have cZ : Continuous zeta := continuous_iff_continuousAt.mpr (fun s=>(zD s).continuousAt)
    have cT : Continuous t := continuous_iff_continuousAt.mpr (fun s=>(tD s).continuousAt)
    let arc(s:ℝ):ℝ×B:=(t s,x s)
    have piece:C30RTod5SharpFilledTimedPathPiece A F s₀ C (τ,Ξ (θ,l)) (τ+k,Ξ (θ+P 1,r)):=by
      refine ⟨arc,cT.continuousOn.prodMk (S.continuousOn.comp cZ.continuousOn zO),?_,?_,?_⟩
      · simp [arc,t,x,zeta,P,ρ]
      · have endR:l+d=r:=by dsimp only [d];ring
        simp [arc,t,x,zeta,ρ,endR]
      intro s s0
      have U := Ioo_subset_Icc_self s0
      have XF : MDifferentiableAt 𝓘(ℝ,ℝ×ℝ) CutModel Ξ (zeta s) :=
        (S.contMDiffAt (Oo.mem_nhds (zO s U))).mdifferentiableAt (by simp)
      have ZF : MDifferentiableAt RModel 𝓘(ℝ,ℝ×ℝ) zeta s :=
        mdifferentiableAt_iff_differentiableAt.mpr (zD s).differentiableAt
      let J : (ℝ×ℝ)→L[ℝ]SpaceModel := mfderiv 𝓘(ℝ,ℝ×ℝ) CutModel Ξ (zeta s)
      have ji : mfderiv RModel 𝓘(ℝ,ℝ×ℝ) zeta s (show ℝ from 1)=(a s,d) := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ zeta s (1:ℝ)=(a s,d)
        rw [(zD s).hasFDerivAt.fderiv]
        simp
      have dX : mfderiv RModel CutModel x s (show ℝ from 1)=J (a s,d) := by
        unfold x
        rw [mfderiv_comp s XF ZF]
        change J (mfderiv RModel 𝓘(ℝ,ℝ×ℝ) zeta s (show ℝ from 1))=J (a s,d)
        rw [ji]
      let V := (-speed (ρ s)) • J (1,0)
      let W := J (0,1)
      have jsrc : J (a s,d)=k • V+d • W := by
        dsimp only [V,W]
        rw [smul_smul,←map_smul,←map_smul,←map_add]
        congr 1
        ext <;> simp [a] <;> ring
      obtain ⟨p,src,native⟩:=pay (zeta s).1 (zeta s).2 (bounded s U) (d/k) dw
      let K:=mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) (x s)
      have chartD:MDifferentiableAt CutModel 𝓘(ℝ,SpaceModel) (A.chart p) (x s):=
        ((hq p).contMDiffAt ((A.chart p).open_source.mem_nhds src)).mdifferentiableAt (by simp)
      have xD:MDifferentiableAt RModel CutModel x s:=XF.comp s ZF
      have pd:MDifferentiableAt RModel 𝓘(ℝ,SpaceModel) ((A.chart p)∘x) s:=chartD.comp s xD
      have fD:fderiv ℝ ((A.chart p)∘x) s (1:ℝ)=K (k • V+d • W):=by
        have D₀:=mfderiv_comp_apply s chartD xD (1:ℝ)
        rw [mfderiv_eq_fderiv,dX,jsrc] at D₀
        exact D₀
      have second:(A.chart p)∘Prod.snd∘arc=(A.chart p)∘x:=rfl
      refine ⟨p,src,(tD s).differentiableAt,?_ ,?_⟩
      · rw [second]
        exact mdifferentiableAt_iff_differentiableAt.mp pd
      change let y:=A.chart p (x s)
        let G:=(F.nativeSharp s₀).metricAt 0 p
        let z:=actualFillingNativeADMRead p y
        let ref:=actualAxisRepack.symm ((1:ℝ),C.v p y)
        let v:=actualAxisRepack.symm (deriv t s, fderiv ℝ ((A.chart p)∘Prod.snd∘arc) s (1:ℝ))
        chartB G z v v<0 ∧ chartB G z v ref<0
      rw [(tD s).deriv,second,fD]
      have col:actualAxisRepack.symm (k,K (k • V+d • W))=
          k • actualAxisRepack.symm ((1:ℝ),K (V+(d/k) • W)):=by
        apply actualAxisRepack.injective
        simp only [map_smul,ContinuousLinearEquiv.apply_symm_apply]
        apply Prod.ext
        · change k=k*1
          exact (mul_one _).symm
        · change K (k • V+d • W)=k • K (V+(d/k) • W)
          calc
            K (k • V+d • W) = K (k • (V+(d/k) • W)) := by
              have turn : k • ((d/k) • W)=d • W := by
                rw [smul_smul,show k*(d/k)=d by field_simp [k0.ne']]
              rw [smul_add,turn]
            _ = _ := K.map_smul k _
      rw [col]
      dsimp only at native
      change chartB ((F.nativeSharp s₀).metricAt 0 p) (actualFillingNativeADMRead p (A.chart p (x s)))
        (actualAxisRepack.symm ((1:ℝ),K (V+(d/k) • W)))
        (actualAxisRepack.symm ((1:ℝ),K (V+(d/k) • W)))<0 ∧ _ at native
      simp only [map_smul,_root_.smul_apply,smul_eq_mul]
      exact ⟨mul_neg_of_pos_of_neg k0 (mul_neg_of_pos_of_neg k0 native.1),mul_neg_of_pos_of_neg k0 native.2⟩
    exact Relation.ReflTransGen.single ⟨piece⟩
  exact ⟨P 1,path⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_native_radial_perturbations_of_one_actual_temporal_band_give_real_paths_with_the_same_integrated_angular_phase_at_every_starting_time
