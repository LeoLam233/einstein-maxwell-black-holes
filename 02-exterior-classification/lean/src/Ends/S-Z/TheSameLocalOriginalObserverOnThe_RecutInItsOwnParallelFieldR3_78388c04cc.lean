import C30RSeatEndsEverySignedObserverGaugeOnTwoActualAffineMeasuresInTheSameTrueMaximalRayGivesTheExactRelativeAdvanceAndPositiveMultiplierR4
import C30RSeatEndsAffineLift

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private theorem rescaleAtWrittenState (p:M)(x k:SpaceTimeModel)(c:ℝ):
    phaseScale c (phaseOut p (x,k))=phaseOut p (x,c • k):=by
  refine Prod.ext ?_ ?_
  · rfl
  · change c • (mfderiv STModel STModel (extChartAt STModel p).symm x) k =
      (mfderiv STModel STModel (extChartAt STModel p).symm x) (c • k)
    exact ((mfderiv STModel STModel (extChartAt STModel p).symm x).map_smul c k).symm
private theorem rescaleTwice (a b:ℝ)(z:M×SpaceTimeModel):phaseScale a (phaseScale b z)=phaseScale (a*b) z:=
  Prod.ext rfl (smul_smul a b z.2)

/-- The true affine chart date r, its speed a and its inverse ψ are those of
the *provided* original strip. These are sufficient to give all terms in the
small-time moving-height formula, including its true recut parameter. The
result carries the exact location of the stationary image, not only the
affine relation between the two selected labels. -/
theorem an_original_observer_normalization_on_a_true_native_cut_reads_both_the_exact_stationary_image_and_its_relative_affine_clock_on_the_same_receiver
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(ord:p∈H.Hplus)(A:OriginalNormalizedSmoothNullLeafRoom H p)
    (f:(ℝ×ℝ)→ℝ)(f0:f 0=0)(fs:ContDiffAt ℝ ∞ f 0)
    (n:OriginalOneSheetWidePlane→ℝ)(nn:n 0≠0)(ns:ContDiffAt ℝ ∞ n 0)
    (r a:OriginalOneSheetWidePlane→ℝ)(ψ:(ℝ×ℝ)×ℝ→ℝ)
    (cal:∀ᶠ y:ℝ×ℝ in 𝓝 0,r (0,y)=0 ∧ a (0,y)=1)
    (ra:∀ᶠ z:OriginalOneSheetWidePlane in 𝓝 0,ContDiffAt ℝ ∞ r z ∧ ContDiffAt ℝ ∞ a z ∧ ψ (z.2,r z)=z.1):
    let E:=OriginalOneSheetWidePlane;let Y:=ℝ×ℝ;let j:=fun z:E=>A.trueAffineExtendedRoom (z,0)
    let v:=fun z:E=>fderiv ℝ j z ((1:ℝ),(0:Y));let F:=fun y:Y=>(f y,y)
    let u:=fun z:E=>(ψ (z.2,z.1),z.2);let J:=j∘u;let K:=fun z:E=>(a (u z))⁻¹ • v (u z)
    let seed:=fun y:Y=>phaseOut p (j (0,y),v (0,y))
    let h:=r∘F;let l:=fun y:Y=>a (F y)/n (F y)
    let Z:=fun y:Y=>phaseScale (n (F y))⁻¹ (phaseOut p (j (F y),v (F y)))
    let P:=fun z:E=>(A.read (H.flow.eval z.1 (A.actualTimeAngleSweep (0,z.2)))).2.1
    (∀ᶠ z:E in 𝓝 0,0<a (u z) ∧ J z∈(extChartAt STModel p).target ∧
      z.1∈H.originalCenteredAffineDomain (seed z.2) ∧ H.originalCenteredAffinePhase (seed z.2) z.1=phaseOut p (J z,K z))→
    ∃d α τ:E→ℝ,d 0=0 ∧ α 0=1 ∧ P 0=0 ∧ h 0=0 ∧
      ContDiffAt ℝ (1+1) d 0 ∧ ContDiffAt ℝ (1+1) P 0 ∧
      ContDiffAt ℝ (1+1) α 0 ∧ ContDiffAt ℝ (1+1) h 0 ∧ ContDiffAt ℝ (1+1) l 0 ∧ l 0≠0 ∧
      (∀ᶠ y:Y in 𝓝 0,J (h y,y)=j (F y) ∧ l y • K (h y,y)=(n (F y))⁻¹ • v (F y) ∧
         Z y=phaseOut p (J (h y,y),l y • K (h y,y))) ∧
      ∀ᶠ z:E in 𝓝 0,0<α z ∧ ActualAffineRead H (H.stationaryPhase z.1 (Z z.2)) (Z (P z)) (τ z,α z) ∧
        H.flow.eval z.1 ((extChartAt STModel p).symm (J (h z.2,z.2)))∈(extChartAt STModel p).source ∧
        H.stationWrite z.1 p p (J (h z.2,z.2))=J (d z,P z) ∧
        fderiv ℝ (H.stationWrite z.1 p p) (J (h z.2,z.2)) (l z.2 • K (h z.2,z.2))=
          α z • (l (P z) • K (d z,P z)):=by
  classical
  intro E Y j v F u J K seed h l Z P geo
  let D:=E×ℝ
  let ins:=fun z:E=>(z,f z.2)
  let qq:=fun b:D=>A.read (H.flow.eval b.1.1 (A.actualTimeAngleSweep (b.2,b.1.2)))
  let ht:=fun b:D=>(qq b).1
  let dr:=fun b:D=>(ht b,P b.1)
  let gain:=fun b:D=>fderiv ℝ ht b ((0:E),1)
  let dr':=dr∘ins
  let d:=r∘dr'
  let mult:=fun z:E=>gain (ins z)*a (dr' z)/n (F z.2)
  let α:=fun z:E=>mult z/l (P z)
  let τ:=fun z:E=>(h (P z)-d z)/mult z
  have F0:F 0=0:=Prod.ext f0 rfl
  have Fc:ContDiffAt ℝ ∞ F 0:=fs.prodMk contDiffAt_id
  have Ft:Tendsto F (𝓝 (0:Y)) (𝓝 0):=F0 ▸ Fc.continuousAt.tendsto
  have ins0:ins 0=0:=Prod.ext rfl f0
  have inz:ContDiffAt ℝ ∞ ins 0:=contDiffAt_id.prodMk (fs.comp (f:=fun z:E=>z.2) 0 contDiff_snd.contDiffAt)
  have it:Tendsto ins (𝓝 (0:E)) (𝓝 0):=ins0 ▸ inz.continuousAt.tendsto
  obtain ⟨dr0,b0,drs,read⟩:=A.the_velocity_of_the_same_true_stationary_translate_in_an_original_ordinary_room_is_its_own_strictly_positive_native_clock_speed_times_the_actual_receiving_written_phase ord
  have orig:dr 0=0:=dr0
  have dc:ContDiffAt ℝ ∞ dr' 0:=(show ContDiffAt ℝ ∞ dr (ins 0) from ins0.symm ▸ drs).comp 0 inz
  have de:dr' 0=0:=by change dr (ins 0)=_;rw [ins0,orig]
  have dt:Tendsto dr' (𝓝 (0:E)) (𝓝 0):=by simpa only [de] using dc.continuousAt.tendsto
  have P0:P 0=0:=congrArg Prod.snd de
  have Ps:ContDiffAt ℝ ∞ P 0:=dc.snd
  have Pt:Tendsto P (𝓝 (0:E)) (𝓝 0):=P0 ▸ Ps.continuousAt.tendsto
  obtain ⟨R0,A0⟩:=cal.self_of_nhds
  have za:a (0:E)=1:=A0
  have rs:=ra.self_of_nhds.1;have ast:=ra.self_of_nhds.2.1
  have H0:h 0=0:=by change r (F 0)=_;rw [F0];exact R0
  have hs:ContDiffAt ℝ ∞ h 0:=(show ContDiffAt ℝ ∞ r (F 0) from F0.symm ▸ rs).comp 0 Fc
  have ds:ContDiffAt ℝ ∞ d 0:=(show ContDiffAt ℝ ∞ r (dr' 0) from de.symm ▸ rs).comp 0 dc
  have d0:d 0=0:=by change r (dr' 0)=_;rw [de];exact R0
  have ls:ContDiffAt ℝ ∞ l 0:=((show ContDiffAt ℝ ∞ a (F 0) from F0.symm ▸ ast).comp 0 Fc).div
    ((show ContDiffAt ℝ ∞ n (F 0) from F0.symm ▸ ns).comp 0 Fc) (F0.symm ▸ nn)
  have l0:l 0=(n 0)⁻¹:=by change a (F 0)/n (F 0)=_;rw [F0,za,one_div]
  have lz:l 0≠0:=l0.trans_ne (inv_ne_zero nn)
  have g0:gain (ins 0)=1:=ins0.symm ▸ b0
  have m0:mult 0=(n 0)⁻¹:=by change gain (ins 0)*a (dr' 0)/n (F 0)=_;rw [g0,de,F0,za,one_mul,one_div]
  have α0:α 0=1:=by change mult 0/l (P 0)=_;rw [P0,m0,l0,div_self (inv_ne_zero nn)]
  have bs:ContDiffAt ℝ ∞ (gain∘ins) 0:=(show ContDiffAt ℝ ∞ gain (ins 0) from ins0.symm ▸ read.self_of_nhds.2.1).comp 0 inz
  have ac:ContDiffAt ℝ ∞ (a∘dr') 0:=(show ContDiffAt ℝ ∞ a (dr' 0) from de.symm ▸ ast).comp 0 dc
  have nF:ContDiffAt ℝ ∞ (n∘F) 0:=(show ContDiffAt ℝ ∞ n (F 0) from F0.symm ▸ ns).comp 0 Fc
  have ms:ContDiffAt ℝ ∞ mult 0:=(bs.mul ac).div (nF.comp (f:=fun z:E=>z.2) 0 contDiff_snd.contDiffAt) (F0.symm ▸ nn)
  have αs:ContDiffAt ℝ ∞ α 0:=ms.div ((show ContDiffAt ℝ ∞ l (P 0) from P0.symm ▸ ls).comp 0 Ps) (P0.symm ▸ lz)
  have hp:∀ᶠ z:E in 𝓝 0,0<α z:=αs.continuousAt.eventually (Ioi_mem_nhds (α0.symm ▸ zero_lt_one))
  have htend:Tendsto (fun y:Y=>(h y,y)) (𝓝 0) (𝓝 (0:E)):=by
    have eq:(h (0:Y), (0:Y))=(0:E):=Prod.ext H0 rfl;exact eq ▸ (hs.continuousAt.prodMk continuousAt_id).tendsto
  have dtend:Tendsto (fun z:E=>(d z,P z)) (𝓝 0) (𝓝 (0:E)):=by
    have eq:(d (0:E),P 0)=(0:E):=Prod.ext d0 P0
    have ht := (ds.continuousAt.prodMk Ps.continuousAt).tendsto
    exact Eq.mp (congrArg (fun z:E=>Tendsto (fun x:E=>(d x,P x)) (𝓝 (0:E)) (𝓝 z)) eq) ht
  have ns₀:∀ᶠ y:Y in 𝓝 0,n (F y)≠0:=nF.continuousAt.eventually_ne (by change n (F 0)≠0; rw [F0];exact nn)
  have meas:∀ᶠ y:Y in 𝓝 0,J (h y,y)=j (F y) ∧ l y • K (h y,y)=(n (F y))⁻¹ • v (F y) ∧
       Z y=phaseOut p (J (h y,y),l y • K (h y,y)):=by
    filter_upwards [Ft.eventually ra,htend.eventually geo,ns₀] with y rj g nz
    have readu:u (h y,y)=F y:=Prod.ext rj.2.2 rfl
    have good:0<a (F y):=readu ▸ g.1
    have vel:l y • K (h y,y)=(n (F y))⁻¹ • v (F y):=by
      change (a (F y)/n (F y)) • ((a (u (h y,y)))⁻¹ • v (u (h y,y)))=_
      rw [readu,smul_smul];congr 1;field_simp [nz,good.ne']
    refine ⟨congrArg j readu,vel,?_⟩
    change phaseScale _ (phaseOut p (_,_))=_
    rw [rescaleAtWrittenState,vel,show J (h y,y)=j (F y) from congrArg j readu]
  let sndT:Tendsto (Prod.snd:E→Y) (𝓝 0) (𝓝 0):=continuous_snd.tendsto _
  refine ⟨d,α,τ,d0,α0,P0,H0,ds.of_le (by simp),Ps.of_le (by simp),αs.of_le (by simp),hs.of_le (by simp),ls.of_le (by simp),lz,meas,?_⟩
  filter_upwards [hp,it.eventually read,dt.eventually ra,dtend.eventually geo,Pt.eventually (htend.eventually geo),
    sndT.eventually (htend.eventually geo),sndT.eventually meas,Pt.eventually meas,sndT.eventually ns₀,
    Pt.eventually (ls.continuousAt.eventually_ne lz),ms.continuousAt.eventually_ne (m0.trans_ne (inv_ne_zero nn))] with z pos landing ar gau recu source sc rc nz nr non
  have dstCord:u (d z,P z)=dr' z:=Prod.ext ar.2.2 rfl
  have origPhase:=landing.2.2
  let X:=H.stationaryPhase z.1 (Z z.2)
  let R:=phaseOut p (J (d z,P z),K (d z,P z))
  let L:=phaseOut p (J (h (P z),P z),K (h (P z),P z))
  have aN:0<a (dr' z):=dstCord ▸ gau.1
  obtain ⟨_,lin,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  have actual:X=phaseScale (mult z) R:=by
    change H.stationaryPhase z.1 (phaseScale (n (F z.2))⁻¹ (phaseOut p (j (F z.2),v (F z.2))))=_
    rw [lin,origPhase,rescaleTwice]
    change phaseScale ((n (F z.2))⁻¹*gain (ins z)) (phaseOut p (j (dr' z),v (dr' z)))=
      phaseScale (mult z) (phaseOut p (j (u (d z,P z)),(a (u (d z,P z)))⁻¹ • v (u (d z,P z))))
    rw [dstCord,rescaleAtWrittenState,rescaleAtWrittenState,smul_smul]
    congr 2
    apply congrArg (fun c : ℝ => c • v (dr' z))
    change (n (F z.2))⁻¹*gain (ins z)=(gain (ins z)*a (dr' z)/n (F z.2))*(a (dr' z))⁻¹
    field_simp [nz,aN.ne'] <;> ring
  have dest:Z (P z)=phaseScale (l (P z)) L:=rc.2.2.trans (rescaleAtWrittenState p _ _ _).symm
  have witness:=signed_gauges_at_two_measured_original_affine_points_on_the_same_physical_generator_own_their_true_relative_affine_clock_and_speed H (seed (P z)) R L (d z) (h (P z)) (mult z) (l (P z)) gau.2.2.1 recu.2.2.1 gau.2.2.2 recu.2.2.2 non nr pos
  have moved:H.stationaryPhase z.1 (phaseOut p (J (h z.2,z.2),l z.2 • K (h z.2,z.2)))=
      phaseScale (α z) (phaseOut p (J (d z,P z),l (P z) • K (d z,P z))):=by
    rw [←sc.2.2,←rescaleAtWrittenState,rescaleTwice,show α z*l (P z)=mult z from div_mul_cancel₀ _ nr];exact actual
  obtain ⟨target,hit,vel⟩:=the_written_original_stationary_phase_equality_pays_both_the_event_and_the_vector_channel_of_the_same_native_translation
    H z.1 p p _ _ _ _ _ source.2.1 gau.2.1 moved
  refine ⟨pos,?_,target,hit,vel⟩
  change ActualAffineRead H X (Z (P z)) (τ z,α z)
  rw [actual,dest]
  exact witness
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_original_observer_normalization_on_a_true_native_cut_reads_both_the_exact_stationary_image_and_its_relative_affine_clock_on_the_same_receiver
