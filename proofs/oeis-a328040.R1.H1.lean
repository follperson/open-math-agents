import OMAReductions.R_oeis_a328040_R1

/-!
# A nonrepunit circular-prime base for every prime of index 3 through 10000

@PieLord757 registered the statement of OEIS A328040. @goldjoshua81-dev
registered this finite step and reported the two-digit witness search.
@follperson with OpenAI Codex (gpt-6.2-astra) formalized the rotation
criterion, constructed the arithmetic certificates and proved the step in Lean.
-/

/-! Finite arithmetic certificate for OEIS A328040, reduction R1.H1.
The prime-count and witness tables are generated from an elementary sieve;
all checks are replayed by Lean's kernel. The primorial test and packed rank
certificate follow the verified pattern of @follperson/OpenAI Codex in
`prime-count-exclusion/PackedRank500.lean`.
-/
namespace A328040Arithmetic

private def test (cut product n : ℕ) : Bool :=
  if n ≤ cut then decide n.Prime else Nat.beq (n.gcd product) 1

private lemma test_iff (cut product n : ℕ) (hc : 2 ≤ cut)
    (hprod : product = primorial cut) (hn : n ≤ cut^2) :
    test cut product n = true ↔ n.Prime := by
  unfold test
  split_ifs with h
  · simp
  rw [Nat.beq_eq,hprod]
  change n.Coprime (primorial cut) ↔ n.Prime
  constructor
  · intro co
    by_contra hp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hb : n.minFac ≤ cut := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hq.dvd_primorial_iff.mpr hb)
    rw [co.gcd_eq_one] at hd
    exact hq.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_primorial_iff.mp hd))

private def smallTest (n : ℕ) : Bool := test 37 7420738134810 n
private theorem smallTest_iff (n : ℕ) (hn : n ≤ 1369) :
    smallTest n = true ↔ n.Prime :=
  test_iff 37 _ n (by decide) (by decide +kernel) hn

private theorem primorial_fast (m : ℕ) (hm : m ≤ 1369) :
    primorial m = ∏ p ∈ (Finset.range (m+1)).filter (fun p => smallTest p = true), p := by
  unfold primorial
  apply Finset.prod_congr
  · exact Finset.filter_congr (fun n hn =>
      (smallTest_iff n (by have := Finset.mem_range.mp hn; omega)).symm)
  · intro p hp
    rfl

private def primeTest (n : ℕ) : Bool :=
  test 324 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570 n

private theorem primeTest_iff (n : ℕ) (hn : n ≤ 104976) :
    primeTest n = true ↔ n.Prime := by
  unfold primeTest
  apply test_iff 324 _ n (by decide)
    (by rw [primorial_fast 324 (by decide)]; decide +kernel) hn



private def packedCheckpoints : ℕ := 0x270b270426ff26f826f326f026ea26e526e026da26d426cd26c426c026ba26b726b226ad26a526a2269e26972692268f268a2688267f267c26772672266d266a2665265f26582653264d26492644263d2636263126282621261c26152611260a260525ff25f925f225ec25e625e025db25d525cd25c825c225bf25b925b425af25aa25a6259e259a2592258d25892583257e257a25752571256c2564255e25582554254b25482543253d253a2534252e25262521251b2512250d2508250124fc24f724f324ec24e424df24da24d524d224cf24c924c324bd24b724b224af24aa24a2249e24982491248d248a2483247f247c2474246f246b2463245d24572453244f24472443243d24372432242c242a2424241e24172413240c2405240023fb23f623ee23e823e423dc23d523d023c923c323bf23ba23b223ac23a923a3239a23972390238a2383237f237a2375237023692360235c235723532351234d2347233f233a2335232d23282322231b23172312230d230522fe22f722ef22e922e622e022d522d022ca22c322be22b922b522ad22aa22a3229f229b22972291228b2285227f227a2275226c22652262225d22572251224e22492243223f22382233222c22292224221c221722102208220221fc21f521f021ec21e521df21d721d121cb21c721c121bc21b621af21a821a3219d2193218f218821842181217c21782173216f216b21682164215f21592153214f214a2142213a2133212b21262122211c21162110210a2105210020f920f520f220ec20e720e420dd20d820d320ca20c420bd20b720b020ab20a820a3209d20992094208e20862081207c20772071206e20652061205a2055204f204b20462041203a20352032202b2023201e20172013200b200620001ffb1ff71ff11fed1fe81fe41fdd1fd81fd41fcb1fc61fc11fb81fb61fb11fab1fa71fa11f9f1f961f911f8e1f861f801f791f751f701f6b1f621f5c1f591f511f491f441f3f1f3a1f321f2c1f261f221f1d1f171f101f0d1f061f021efa1ef31eeb1ee81ee01edb1ed21ecc1ec71ec21ebe1eb91eb31eac1ea41ea01e9d1e951e901e861e821e7d1e771e701e6c1e681e611e5a1e551e4f1e481e441e3f1e3c1e351e2e1e2a1e261e201e191e121e0e1e0b1e051e011df91df51def1dea1de51de11ddb1dd31dcd1dc61dbd1db71db21dab1da41d9e1d991d951d8f1d8a1d841d7e1d791d741d701d6b1d621d5d1d581d541d4d1d4a1d431d3f1d371d321d2f1d291d241d1c1d171d0d1d0a1d051cfd1cf81cf11ceb1ce71ce11ce01cd81cd01ccb1cc31cc11cb91cb31cae1ca81ca21c9d1c951c8f1c891c841c7f1c791c751c711c691c631c5c1c571c511c4b1c461c421c401c3b1c351c2f1c261c201c1d1c161c0d1c091c051bfe1bfc1bf61bf01be91be41bdd1bd81bd01bc91bc21bbe1bb71bb31baf1baa1ba21b9b1b921b8a1b871b801b7c1b741b6c1b651b611b5d1b571b521b4b1b461b401b3b1b351b2f1b271b201b1a1b141b0f1b081b021afe1afa1af81af61aed1ae51ae01add1ad51ad01acb1ac51ac31aba1ab61aaf1aa91aa41aa11a981a921a8f1a8c1a871a811a7c1a771a731a6b1a651a5e1a571a531a4e1a461a401a371a321a2e1a271a1f1a1a1a141a0e1a081a0219fe19f619f219ec19e519e019da19d519d219ce19ca19c319be19b619b319ac19a7199f1998198e198a1984197e19791975196e1965195f195b1955194f194a19461941193819351930192c19281922191e19181913190d190a190618ff18f918f018e918e118db18d518cc18c418c018bc18b818b218ac18a618a0189c18961892188b1885187e187a18771870186d18681860185a1852184e18491846184018381832182a1823181e181818131810180a1807180117fd17f417f117ea17e417db17d817d217ce17c917c317bf17b917b217ac17a617a2179f179a1794178c17871782177c1773176b17691761175b1754174b1746173d173c17371731172c17261722171c1714170e170c170316fd16f516f016eb16e616df16d816d016cb16c616c116bd16b616b116aa16a4169c1696169116881683167b1675166f16691663165a1654164f164a1644163f16381633162f1627161e1619161216091605160015fb15f715f015ec15e515e015d915d415ce15c915c515bf15ba15b415ac15a5159c15971590158d15881582157f15791571156b15651560155a1551154d15491542153e15381532152c1524151f15181512150c1508150014fb14f514ee14eb14e514e014db14d414cf14ca14c314be14b814b114ab14a6149f1499149114881481147e14771470146d14671460145b1454144f144c14471442143a14371431142a1425142014191411140a1404140013f913f213ec13e613e113db13d313ce13c913c413bb13b513ae13a813a5139e13961390138a1385137e13761371136c13661361135c13561352134b13461340133b1332132c1326131d131a1313130c1306130312fa12f412f112ee12e812e212db12d512cf12c912c212bc12b712b112ac12a5129f129912941291128a1284127f12791273126e126a1263125c12561252124a12461243123c1235123012291223121b1217120d120a1205120311fb11f411ed11e711de11d811d411cd11c911c311bc11b711b211ab11a911a3119e119a1196118f11891183117c1177116d11671162115e1153114c1146114111371133112d1127111e11171111110b110710fd10f710f110ec10e610e210da10d210cc10c610c010ba10b310ac10a710a4109c10971090108b10871084107e10771071106b1065106010571051104c10451041103a1036102f10281023101c1014100d100910020ffc0ff70ff00fe80fe00fdb0fda0fd40fd00fc60fc10fb90fb60fb20faa0fa60fa00f9b0f980f910f8a0f810f7a0f760f6e0f690f630f5e0f590f520f4c0f440f3f0f360f2f0f2a0f220f1c0f150f110f0a0f040eff0ef90ef40eeb0ee60ee00ed90ed30ed10ecc0ec40ec00eb80eb40eac0ea70ea20e9a0e940e900e8b0e840e7f0e790e720e6c0e640e5e0e590e520e490e440e3c0e3a0e350e2f0e290e230e1b0e170e0e0e060dff0df90df20dea0de80de10ddb0dd40dcc0dc50dc00db80db30daf0da80da10d9b0d940d890d830d7e0d770d700d680d630d5f0d5b0d560d4f0d490d440d3c0d390d340d2d0d250d1d0d160d100d0a0d050cfd0cf70cf20cea0ce50cdf0cd80cd40ccf0cca0cc30cbd0cb30caf0caa0ca60c9e0c9a0c950c8f0c880c840c7f0c760c710c6b0c640c5b0c570c510c4d0c460c400c3a0c340c2a0c200c1a0c140c0f0c080c040bfe0bf80bf30bed0be50be00bd70bce0bc80bc40bbd0bb80bb10bad0ba80ba30b9f0b980b910b8a0b840b7d0b780b6e0b660b620b5d0b580b500b4a0b430b3c0b360b310b2a0b230b1d0b160b100b0a0b020afb0afa0af00aeb0ae40add0ad70ad10acb0ac50abf0ab90ab40aaf0aa90aa50a9f0a9a0a930a8d0a8b0a840a7e0a740a6c0a670a5e0a570a500a4b0a430a3a0a340a300a2c0a250a200a190a140a0b0a0309fd09f609f209ea09e309dc09d509d009cb09c409bd09b909b209ab09a2099c0997099009890982097d0974096d0966095d09570954094d0945093f09380931092a0926091e09180913090e0908090308fa08f408ee08e808df08da08d108ca08c308be08b708b108ae08a6089d0894088e08880880087a0875086f086a08650862085c08550851084d0846083e08380831082a0822081a0814080e080507ff07fa07f207ed07e807e007d907d207ca07c207bf07b707b107aa07a3079c07970792078d0784077f07780772076c07650761075a0755074c0746074107380734072c0726071c071607100709070206fa06f106eb06e406dd06d906d206cb06c506ba06b406ad06a406a006960691068b06870680067b0676067006690661065c0653064b0645064006380632062c0626062106180613060b060405fc05f605ef05ea05e105da05d105ca05c305bd05b405af05a605a0059a0592058d0581057d05770571056d0565055e05590552054c0545053e05380531052a0523051e0517050f0509050304fc04f704f004e604e104da04d104cd04c604bf04b804af04a904a0049c0495048b0485047c0476046e0467046104590454044c0445043c0433042c0424042104190414040b040403fe03f503ef03ea03e103db03d603cd03c703be03b403ad03a903a1039c0394038e03890380037903710369036303590354034b03460342033803300327032103190311030c030702fc02f502ee02e302de02d702ce02c402c002b902b202ad02a4029b0291028b0286027f0277026f0267025f02580252024c0242023d0234022d0225021b0214020d020601fe01f601eb01e201de01d401cd01c401bd01b701af01a801a1019901910186017d0177016f0168015e0156014d0146013e0135012b0125011b0116010d010500fb00f200e900de00d900cf00c600be00b500ac00a2009a00910087007e0073006900610056004c00420036002b001f00120000
private def atBlock (b : ℕ) := (packedCheckpoints >>> (16*b)) % 65536
private def segment (b k : ℕ) := (List.range' b k).countP primeTest
private def blockOK (i : ℕ) : Prop :=
  atBlock (i+1) = atBlock i + segment (64*i) 64

private lemma segment_correct (b k : ℕ) (hend : b+k ≤ 104976) :
    Nat.count Nat.Prime (b+k) = Nat.count Nat.Prime b + segment b k := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega)]
    simp [segment, List.range'_1_concat, Nat.add_assoc,
      primeTest_iff (b+k) (by omega)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part0 : ∀ i : Fin 4, 4*0+i.val < 1636 → blockOK (4*0+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part1 : ∀ i : Fin 4, 4*1+i.val < 1636 → blockOK (4*1+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part2 : ∀ i : Fin 4, 4*2+i.val < 1636 → blockOK (4*2+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part3 : ∀ i : Fin 4, 4*3+i.val < 1636 → blockOK (4*3+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part4 : ∀ i : Fin 4, 4*4+i.val < 1636 → blockOK (4*4+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part5 : ∀ i : Fin 4, 4*5+i.val < 1636 → blockOK (4*5+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part6 : ∀ i : Fin 4, 4*6+i.val < 1636 → blockOK (4*6+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part7 : ∀ i : Fin 4, 4*7+i.val < 1636 → blockOK (4*7+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part8 : ∀ i : Fin 4, 4*8+i.val < 1636 → blockOK (4*8+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part9 : ∀ i : Fin 4, 4*9+i.val < 1636 → blockOK (4*9+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part10 : ∀ i : Fin 4, 4*10+i.val < 1636 → blockOK (4*10+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part11 : ∀ i : Fin 4, 4*11+i.val < 1636 → blockOK (4*11+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part12 : ∀ i : Fin 4, 4*12+i.val < 1636 → blockOK (4*12+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part13 : ∀ i : Fin 4, 4*13+i.val < 1636 → blockOK (4*13+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part14 : ∀ i : Fin 4, 4*14+i.val < 1636 → blockOK (4*14+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part15 : ∀ i : Fin 4, 4*15+i.val < 1636 → blockOK (4*15+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part16 : ∀ i : Fin 4, 4*16+i.val < 1636 → blockOK (4*16+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part17 : ∀ i : Fin 4, 4*17+i.val < 1636 → blockOK (4*17+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part18 : ∀ i : Fin 4, 4*18+i.val < 1636 → blockOK (4*18+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part19 : ∀ i : Fin 4, 4*19+i.val < 1636 → blockOK (4*19+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part20 : ∀ i : Fin 4, 4*20+i.val < 1636 → blockOK (4*20+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part21 : ∀ i : Fin 4, 4*21+i.val < 1636 → blockOK (4*21+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part22 : ∀ i : Fin 4, 4*22+i.val < 1636 → blockOK (4*22+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part23 : ∀ i : Fin 4, 4*23+i.val < 1636 → blockOK (4*23+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part24 : ∀ i : Fin 4, 4*24+i.val < 1636 → blockOK (4*24+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part25 : ∀ i : Fin 4, 4*25+i.val < 1636 → blockOK (4*25+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part26 : ∀ i : Fin 4, 4*26+i.val < 1636 → blockOK (4*26+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part27 : ∀ i : Fin 4, 4*27+i.val < 1636 → blockOK (4*27+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part28 : ∀ i : Fin 4, 4*28+i.val < 1636 → blockOK (4*28+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part29 : ∀ i : Fin 4, 4*29+i.val < 1636 → blockOK (4*29+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part30 : ∀ i : Fin 4, 4*30+i.val < 1636 → blockOK (4*30+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part31 : ∀ i : Fin 4, 4*31+i.val < 1636 → blockOK (4*31+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part32 : ∀ i : Fin 4, 4*32+i.val < 1636 → blockOK (4*32+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part33 : ∀ i : Fin 4, 4*33+i.val < 1636 → blockOK (4*33+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part34 : ∀ i : Fin 4, 4*34+i.val < 1636 → blockOK (4*34+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part35 : ∀ i : Fin 4, 4*35+i.val < 1636 → blockOK (4*35+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part36 : ∀ i : Fin 4, 4*36+i.val < 1636 → blockOK (4*36+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part37 : ∀ i : Fin 4, 4*37+i.val < 1636 → blockOK (4*37+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part38 : ∀ i : Fin 4, 4*38+i.val < 1636 → blockOK (4*38+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part39 : ∀ i : Fin 4, 4*39+i.val < 1636 → blockOK (4*39+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part40 : ∀ i : Fin 4, 4*40+i.val < 1636 → blockOK (4*40+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part41 : ∀ i : Fin 4, 4*41+i.val < 1636 → blockOK (4*41+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part42 : ∀ i : Fin 4, 4*42+i.val < 1636 → blockOK (4*42+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part43 : ∀ i : Fin 4, 4*43+i.val < 1636 → blockOK (4*43+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part44 : ∀ i : Fin 4, 4*44+i.val < 1636 → blockOK (4*44+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part45 : ∀ i : Fin 4, 4*45+i.val < 1636 → blockOK (4*45+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part46 : ∀ i : Fin 4, 4*46+i.val < 1636 → blockOK (4*46+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part47 : ∀ i : Fin 4, 4*47+i.val < 1636 → blockOK (4*47+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part48 : ∀ i : Fin 4, 4*48+i.val < 1636 → blockOK (4*48+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part49 : ∀ i : Fin 4, 4*49+i.val < 1636 → blockOK (4*49+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part50 : ∀ i : Fin 4, 4*50+i.val < 1636 → blockOK (4*50+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part51 : ∀ i : Fin 4, 4*51+i.val < 1636 → blockOK (4*51+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part52 : ∀ i : Fin 4, 4*52+i.val < 1636 → blockOK (4*52+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part53 : ∀ i : Fin 4, 4*53+i.val < 1636 → blockOK (4*53+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part54 : ∀ i : Fin 4, 4*54+i.val < 1636 → blockOK (4*54+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part55 : ∀ i : Fin 4, 4*55+i.val < 1636 → blockOK (4*55+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part56 : ∀ i : Fin 4, 4*56+i.val < 1636 → blockOK (4*56+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part57 : ∀ i : Fin 4, 4*57+i.val < 1636 → blockOK (4*57+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part58 : ∀ i : Fin 4, 4*58+i.val < 1636 → blockOK (4*58+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part59 : ∀ i : Fin 4, 4*59+i.val < 1636 → blockOK (4*59+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part60 : ∀ i : Fin 4, 4*60+i.val < 1636 → blockOK (4*60+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part61 : ∀ i : Fin 4, 4*61+i.val < 1636 → blockOK (4*61+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part62 : ∀ i : Fin 4, 4*62+i.val < 1636 → blockOK (4*62+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part63 : ∀ i : Fin 4, 4*63+i.val < 1636 → blockOK (4*63+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part64 : ∀ i : Fin 4, 4*64+i.val < 1636 → blockOK (4*64+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part65 : ∀ i : Fin 4, 4*65+i.val < 1636 → blockOK (4*65+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part66 : ∀ i : Fin 4, 4*66+i.val < 1636 → blockOK (4*66+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part67 : ∀ i : Fin 4, 4*67+i.val < 1636 → blockOK (4*67+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part68 : ∀ i : Fin 4, 4*68+i.val < 1636 → blockOK (4*68+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part69 : ∀ i : Fin 4, 4*69+i.val < 1636 → blockOK (4*69+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part70 : ∀ i : Fin 4, 4*70+i.val < 1636 → blockOK (4*70+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part71 : ∀ i : Fin 4, 4*71+i.val < 1636 → blockOK (4*71+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part72 : ∀ i : Fin 4, 4*72+i.val < 1636 → blockOK (4*72+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part73 : ∀ i : Fin 4, 4*73+i.val < 1636 → blockOK (4*73+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part74 : ∀ i : Fin 4, 4*74+i.val < 1636 → blockOK (4*74+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part75 : ∀ i : Fin 4, 4*75+i.val < 1636 → blockOK (4*75+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part76 : ∀ i : Fin 4, 4*76+i.val < 1636 → blockOK (4*76+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part77 : ∀ i : Fin 4, 4*77+i.val < 1636 → blockOK (4*77+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part78 : ∀ i : Fin 4, 4*78+i.val < 1636 → blockOK (4*78+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part79 : ∀ i : Fin 4, 4*79+i.val < 1636 → blockOK (4*79+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part80 : ∀ i : Fin 4, 4*80+i.val < 1636 → blockOK (4*80+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part81 : ∀ i : Fin 4, 4*81+i.val < 1636 → blockOK (4*81+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part82 : ∀ i : Fin 4, 4*82+i.val < 1636 → blockOK (4*82+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part83 : ∀ i : Fin 4, 4*83+i.val < 1636 → blockOK (4*83+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part84 : ∀ i : Fin 4, 4*84+i.val < 1636 → blockOK (4*84+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part85 : ∀ i : Fin 4, 4*85+i.val < 1636 → blockOK (4*85+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part86 : ∀ i : Fin 4, 4*86+i.val < 1636 → blockOK (4*86+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part87 : ∀ i : Fin 4, 4*87+i.val < 1636 → blockOK (4*87+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part88 : ∀ i : Fin 4, 4*88+i.val < 1636 → blockOK (4*88+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part89 : ∀ i : Fin 4, 4*89+i.val < 1636 → blockOK (4*89+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part90 : ∀ i : Fin 4, 4*90+i.val < 1636 → blockOK (4*90+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part91 : ∀ i : Fin 4, 4*91+i.val < 1636 → blockOK (4*91+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part92 : ∀ i : Fin 4, 4*92+i.val < 1636 → blockOK (4*92+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part93 : ∀ i : Fin 4, 4*93+i.val < 1636 → blockOK (4*93+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part94 : ∀ i : Fin 4, 4*94+i.val < 1636 → blockOK (4*94+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part95 : ∀ i : Fin 4, 4*95+i.val < 1636 → blockOK (4*95+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part96 : ∀ i : Fin 4, 4*96+i.val < 1636 → blockOK (4*96+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part97 : ∀ i : Fin 4, 4*97+i.val < 1636 → blockOK (4*97+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part98 : ∀ i : Fin 4, 4*98+i.val < 1636 → blockOK (4*98+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part99 : ∀ i : Fin 4, 4*99+i.val < 1636 → blockOK (4*99+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part100 : ∀ i : Fin 4, 4*100+i.val < 1636 → blockOK (4*100+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part101 : ∀ i : Fin 4, 4*101+i.val < 1636 → blockOK (4*101+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part102 : ∀ i : Fin 4, 4*102+i.val < 1636 → blockOK (4*102+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part103 : ∀ i : Fin 4, 4*103+i.val < 1636 → blockOK (4*103+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part104 : ∀ i : Fin 4, 4*104+i.val < 1636 → blockOK (4*104+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part105 : ∀ i : Fin 4, 4*105+i.val < 1636 → blockOK (4*105+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part106 : ∀ i : Fin 4, 4*106+i.val < 1636 → blockOK (4*106+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part107 : ∀ i : Fin 4, 4*107+i.val < 1636 → blockOK (4*107+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part108 : ∀ i : Fin 4, 4*108+i.val < 1636 → blockOK (4*108+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part109 : ∀ i : Fin 4, 4*109+i.val < 1636 → blockOK (4*109+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part110 : ∀ i : Fin 4, 4*110+i.val < 1636 → blockOK (4*110+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part111 : ∀ i : Fin 4, 4*111+i.val < 1636 → blockOK (4*111+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part112 : ∀ i : Fin 4, 4*112+i.val < 1636 → blockOK (4*112+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part113 : ∀ i : Fin 4, 4*113+i.val < 1636 → blockOK (4*113+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part114 : ∀ i : Fin 4, 4*114+i.val < 1636 → blockOK (4*114+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part115 : ∀ i : Fin 4, 4*115+i.val < 1636 → blockOK (4*115+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part116 : ∀ i : Fin 4, 4*116+i.val < 1636 → blockOK (4*116+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part117 : ∀ i : Fin 4, 4*117+i.val < 1636 → blockOK (4*117+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part118 : ∀ i : Fin 4, 4*118+i.val < 1636 → blockOK (4*118+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part119 : ∀ i : Fin 4, 4*119+i.val < 1636 → blockOK (4*119+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part120 : ∀ i : Fin 4, 4*120+i.val < 1636 → blockOK (4*120+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part121 : ∀ i : Fin 4, 4*121+i.val < 1636 → blockOK (4*121+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part122 : ∀ i : Fin 4, 4*122+i.val < 1636 → blockOK (4*122+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part123 : ∀ i : Fin 4, 4*123+i.val < 1636 → blockOK (4*123+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part124 : ∀ i : Fin 4, 4*124+i.val < 1636 → blockOK (4*124+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part125 : ∀ i : Fin 4, 4*125+i.val < 1636 → blockOK (4*125+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part126 : ∀ i : Fin 4, 4*126+i.val < 1636 → blockOK (4*126+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part127 : ∀ i : Fin 4, 4*127+i.val < 1636 → blockOK (4*127+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part128 : ∀ i : Fin 4, 4*128+i.val < 1636 → blockOK (4*128+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part129 : ∀ i : Fin 4, 4*129+i.val < 1636 → blockOK (4*129+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part130 : ∀ i : Fin 4, 4*130+i.val < 1636 → blockOK (4*130+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part131 : ∀ i : Fin 4, 4*131+i.val < 1636 → blockOK (4*131+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part132 : ∀ i : Fin 4, 4*132+i.val < 1636 → blockOK (4*132+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part133 : ∀ i : Fin 4, 4*133+i.val < 1636 → blockOK (4*133+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part134 : ∀ i : Fin 4, 4*134+i.val < 1636 → blockOK (4*134+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part135 : ∀ i : Fin 4, 4*135+i.val < 1636 → blockOK (4*135+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part136 : ∀ i : Fin 4, 4*136+i.val < 1636 → blockOK (4*136+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part137 : ∀ i : Fin 4, 4*137+i.val < 1636 → blockOK (4*137+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part138 : ∀ i : Fin 4, 4*138+i.val < 1636 → blockOK (4*138+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part139 : ∀ i : Fin 4, 4*139+i.val < 1636 → blockOK (4*139+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part140 : ∀ i : Fin 4, 4*140+i.val < 1636 → blockOK (4*140+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part141 : ∀ i : Fin 4, 4*141+i.val < 1636 → blockOK (4*141+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part142 : ∀ i : Fin 4, 4*142+i.val < 1636 → blockOK (4*142+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part143 : ∀ i : Fin 4, 4*143+i.val < 1636 → blockOK (4*143+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part144 : ∀ i : Fin 4, 4*144+i.val < 1636 → blockOK (4*144+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part145 : ∀ i : Fin 4, 4*145+i.val < 1636 → blockOK (4*145+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part146 : ∀ i : Fin 4, 4*146+i.val < 1636 → blockOK (4*146+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part147 : ∀ i : Fin 4, 4*147+i.val < 1636 → blockOK (4*147+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part148 : ∀ i : Fin 4, 4*148+i.val < 1636 → blockOK (4*148+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part149 : ∀ i : Fin 4, 4*149+i.val < 1636 → blockOK (4*149+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part150 : ∀ i : Fin 4, 4*150+i.val < 1636 → blockOK (4*150+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part151 : ∀ i : Fin 4, 4*151+i.val < 1636 → blockOK (4*151+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part152 : ∀ i : Fin 4, 4*152+i.val < 1636 → blockOK (4*152+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part153 : ∀ i : Fin 4, 4*153+i.val < 1636 → blockOK (4*153+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part154 : ∀ i : Fin 4, 4*154+i.val < 1636 → blockOK (4*154+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part155 : ∀ i : Fin 4, 4*155+i.val < 1636 → blockOK (4*155+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part156 : ∀ i : Fin 4, 4*156+i.val < 1636 → blockOK (4*156+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part157 : ∀ i : Fin 4, 4*157+i.val < 1636 → blockOK (4*157+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part158 : ∀ i : Fin 4, 4*158+i.val < 1636 → blockOK (4*158+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part159 : ∀ i : Fin 4, 4*159+i.val < 1636 → blockOK (4*159+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part160 : ∀ i : Fin 4, 4*160+i.val < 1636 → blockOK (4*160+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part161 : ∀ i : Fin 4, 4*161+i.val < 1636 → blockOK (4*161+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part162 : ∀ i : Fin 4, 4*162+i.val < 1636 → blockOK (4*162+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part163 : ∀ i : Fin 4, 4*163+i.val < 1636 → blockOK (4*163+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part164 : ∀ i : Fin 4, 4*164+i.val < 1636 → blockOK (4*164+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part165 : ∀ i : Fin 4, 4*165+i.val < 1636 → blockOK (4*165+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part166 : ∀ i : Fin 4, 4*166+i.val < 1636 → blockOK (4*166+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part167 : ∀ i : Fin 4, 4*167+i.val < 1636 → blockOK (4*167+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part168 : ∀ i : Fin 4, 4*168+i.val < 1636 → blockOK (4*168+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part169 : ∀ i : Fin 4, 4*169+i.val < 1636 → blockOK (4*169+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part170 : ∀ i : Fin 4, 4*170+i.val < 1636 → blockOK (4*170+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part171 : ∀ i : Fin 4, 4*171+i.val < 1636 → blockOK (4*171+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part172 : ∀ i : Fin 4, 4*172+i.val < 1636 → blockOK (4*172+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part173 : ∀ i : Fin 4, 4*173+i.val < 1636 → blockOK (4*173+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part174 : ∀ i : Fin 4, 4*174+i.val < 1636 → blockOK (4*174+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part175 : ∀ i : Fin 4, 4*175+i.val < 1636 → blockOK (4*175+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part176 : ∀ i : Fin 4, 4*176+i.val < 1636 → blockOK (4*176+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part177 : ∀ i : Fin 4, 4*177+i.val < 1636 → blockOK (4*177+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part178 : ∀ i : Fin 4, 4*178+i.val < 1636 → blockOK (4*178+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part179 : ∀ i : Fin 4, 4*179+i.val < 1636 → blockOK (4*179+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part180 : ∀ i : Fin 4, 4*180+i.val < 1636 → blockOK (4*180+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part181 : ∀ i : Fin 4, 4*181+i.val < 1636 → blockOK (4*181+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part182 : ∀ i : Fin 4, 4*182+i.val < 1636 → blockOK (4*182+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part183 : ∀ i : Fin 4, 4*183+i.val < 1636 → blockOK (4*183+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part184 : ∀ i : Fin 4, 4*184+i.val < 1636 → blockOK (4*184+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part185 : ∀ i : Fin 4, 4*185+i.val < 1636 → blockOK (4*185+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part186 : ∀ i : Fin 4, 4*186+i.val < 1636 → blockOK (4*186+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part187 : ∀ i : Fin 4, 4*187+i.val < 1636 → blockOK (4*187+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part188 : ∀ i : Fin 4, 4*188+i.val < 1636 → blockOK (4*188+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part189 : ∀ i : Fin 4, 4*189+i.val < 1636 → blockOK (4*189+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part190 : ∀ i : Fin 4, 4*190+i.val < 1636 → blockOK (4*190+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part191 : ∀ i : Fin 4, 4*191+i.val < 1636 → blockOK (4*191+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part192 : ∀ i : Fin 4, 4*192+i.val < 1636 → blockOK (4*192+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part193 : ∀ i : Fin 4, 4*193+i.val < 1636 → blockOK (4*193+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part194 : ∀ i : Fin 4, 4*194+i.val < 1636 → blockOK (4*194+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part195 : ∀ i : Fin 4, 4*195+i.val < 1636 → blockOK (4*195+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part196 : ∀ i : Fin 4, 4*196+i.val < 1636 → blockOK (4*196+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part197 : ∀ i : Fin 4, 4*197+i.val < 1636 → blockOK (4*197+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part198 : ∀ i : Fin 4, 4*198+i.val < 1636 → blockOK (4*198+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part199 : ∀ i : Fin 4, 4*199+i.val < 1636 → blockOK (4*199+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part200 : ∀ i : Fin 4, 4*200+i.val < 1636 → blockOK (4*200+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part201 : ∀ i : Fin 4, 4*201+i.val < 1636 → blockOK (4*201+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part202 : ∀ i : Fin 4, 4*202+i.val < 1636 → blockOK (4*202+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part203 : ∀ i : Fin 4, 4*203+i.val < 1636 → blockOK (4*203+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part204 : ∀ i : Fin 4, 4*204+i.val < 1636 → blockOK (4*204+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part205 : ∀ i : Fin 4, 4*205+i.val < 1636 → blockOK (4*205+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part206 : ∀ i : Fin 4, 4*206+i.val < 1636 → blockOK (4*206+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part207 : ∀ i : Fin 4, 4*207+i.val < 1636 → blockOK (4*207+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part208 : ∀ i : Fin 4, 4*208+i.val < 1636 → blockOK (4*208+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part209 : ∀ i : Fin 4, 4*209+i.val < 1636 → blockOK (4*209+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part210 : ∀ i : Fin 4, 4*210+i.val < 1636 → blockOK (4*210+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part211 : ∀ i : Fin 4, 4*211+i.val < 1636 → blockOK (4*211+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part212 : ∀ i : Fin 4, 4*212+i.val < 1636 → blockOK (4*212+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part213 : ∀ i : Fin 4, 4*213+i.val < 1636 → blockOK (4*213+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part214 : ∀ i : Fin 4, 4*214+i.val < 1636 → blockOK (4*214+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part215 : ∀ i : Fin 4, 4*215+i.val < 1636 → blockOK (4*215+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part216 : ∀ i : Fin 4, 4*216+i.val < 1636 → blockOK (4*216+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part217 : ∀ i : Fin 4, 4*217+i.val < 1636 → blockOK (4*217+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part218 : ∀ i : Fin 4, 4*218+i.val < 1636 → blockOK (4*218+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part219 : ∀ i : Fin 4, 4*219+i.val < 1636 → blockOK (4*219+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part220 : ∀ i : Fin 4, 4*220+i.val < 1636 → blockOK (4*220+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part221 : ∀ i : Fin 4, 4*221+i.val < 1636 → blockOK (4*221+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part222 : ∀ i : Fin 4, 4*222+i.val < 1636 → blockOK (4*222+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part223 : ∀ i : Fin 4, 4*223+i.val < 1636 → blockOK (4*223+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part224 : ∀ i : Fin 4, 4*224+i.val < 1636 → blockOK (4*224+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part225 : ∀ i : Fin 4, 4*225+i.val < 1636 → blockOK (4*225+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part226 : ∀ i : Fin 4, 4*226+i.val < 1636 → blockOK (4*226+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part227 : ∀ i : Fin 4, 4*227+i.val < 1636 → blockOK (4*227+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part228 : ∀ i : Fin 4, 4*228+i.val < 1636 → blockOK (4*228+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part229 : ∀ i : Fin 4, 4*229+i.val < 1636 → blockOK (4*229+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part230 : ∀ i : Fin 4, 4*230+i.val < 1636 → blockOK (4*230+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part231 : ∀ i : Fin 4, 4*231+i.val < 1636 → blockOK (4*231+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part232 : ∀ i : Fin 4, 4*232+i.val < 1636 → blockOK (4*232+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part233 : ∀ i : Fin 4, 4*233+i.val < 1636 → blockOK (4*233+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part234 : ∀ i : Fin 4, 4*234+i.val < 1636 → blockOK (4*234+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part235 : ∀ i : Fin 4, 4*235+i.val < 1636 → blockOK (4*235+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part236 : ∀ i : Fin 4, 4*236+i.val < 1636 → blockOK (4*236+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part237 : ∀ i : Fin 4, 4*237+i.val < 1636 → blockOK (4*237+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part238 : ∀ i : Fin 4, 4*238+i.val < 1636 → blockOK (4*238+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part239 : ∀ i : Fin 4, 4*239+i.val < 1636 → blockOK (4*239+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part240 : ∀ i : Fin 4, 4*240+i.val < 1636 → blockOK (4*240+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part241 : ∀ i : Fin 4, 4*241+i.val < 1636 → blockOK (4*241+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part242 : ∀ i : Fin 4, 4*242+i.val < 1636 → blockOK (4*242+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part243 : ∀ i : Fin 4, 4*243+i.val < 1636 → blockOK (4*243+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part244 : ∀ i : Fin 4, 4*244+i.val < 1636 → blockOK (4*244+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part245 : ∀ i : Fin 4, 4*245+i.val < 1636 → blockOK (4*245+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part246 : ∀ i : Fin 4, 4*246+i.val < 1636 → blockOK (4*246+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part247 : ∀ i : Fin 4, 4*247+i.val < 1636 → blockOK (4*247+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part248 : ∀ i : Fin 4, 4*248+i.val < 1636 → blockOK (4*248+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part249 : ∀ i : Fin 4, 4*249+i.val < 1636 → blockOK (4*249+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part250 : ∀ i : Fin 4, 4*250+i.val < 1636 → blockOK (4*250+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part251 : ∀ i : Fin 4, 4*251+i.val < 1636 → blockOK (4*251+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part252 : ∀ i : Fin 4, 4*252+i.val < 1636 → blockOK (4*252+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part253 : ∀ i : Fin 4, 4*253+i.val < 1636 → blockOK (4*253+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part254 : ∀ i : Fin 4, 4*254+i.val < 1636 → blockOK (4*254+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part255 : ∀ i : Fin 4, 4*255+i.val < 1636 → blockOK (4*255+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part256 : ∀ i : Fin 4, 4*256+i.val < 1636 → blockOK (4*256+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part257 : ∀ i : Fin 4, 4*257+i.val < 1636 → blockOK (4*257+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part258 : ∀ i : Fin 4, 4*258+i.val < 1636 → blockOK (4*258+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part259 : ∀ i : Fin 4, 4*259+i.val < 1636 → blockOK (4*259+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part260 : ∀ i : Fin 4, 4*260+i.val < 1636 → blockOK (4*260+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part261 : ∀ i : Fin 4, 4*261+i.val < 1636 → blockOK (4*261+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part262 : ∀ i : Fin 4, 4*262+i.val < 1636 → blockOK (4*262+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part263 : ∀ i : Fin 4, 4*263+i.val < 1636 → blockOK (4*263+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part264 : ∀ i : Fin 4, 4*264+i.val < 1636 → blockOK (4*264+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part265 : ∀ i : Fin 4, 4*265+i.val < 1636 → blockOK (4*265+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part266 : ∀ i : Fin 4, 4*266+i.val < 1636 → blockOK (4*266+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part267 : ∀ i : Fin 4, 4*267+i.val < 1636 → blockOK (4*267+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part268 : ∀ i : Fin 4, 4*268+i.val < 1636 → blockOK (4*268+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part269 : ∀ i : Fin 4, 4*269+i.val < 1636 → blockOK (4*269+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part270 : ∀ i : Fin 4, 4*270+i.val < 1636 → blockOK (4*270+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part271 : ∀ i : Fin 4, 4*271+i.val < 1636 → blockOK (4*271+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part272 : ∀ i : Fin 4, 4*272+i.val < 1636 → blockOK (4*272+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part273 : ∀ i : Fin 4, 4*273+i.val < 1636 → blockOK (4*273+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part274 : ∀ i : Fin 4, 4*274+i.val < 1636 → blockOK (4*274+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part275 : ∀ i : Fin 4, 4*275+i.val < 1636 → blockOK (4*275+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part276 : ∀ i : Fin 4, 4*276+i.val < 1636 → blockOK (4*276+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part277 : ∀ i : Fin 4, 4*277+i.val < 1636 → blockOK (4*277+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part278 : ∀ i : Fin 4, 4*278+i.val < 1636 → blockOK (4*278+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part279 : ∀ i : Fin 4, 4*279+i.val < 1636 → blockOK (4*279+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part280 : ∀ i : Fin 4, 4*280+i.val < 1636 → blockOK (4*280+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part281 : ∀ i : Fin 4, 4*281+i.val < 1636 → blockOK (4*281+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part282 : ∀ i : Fin 4, 4*282+i.val < 1636 → blockOK (4*282+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part283 : ∀ i : Fin 4, 4*283+i.val < 1636 → blockOK (4*283+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part284 : ∀ i : Fin 4, 4*284+i.val < 1636 → blockOK (4*284+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part285 : ∀ i : Fin 4, 4*285+i.val < 1636 → blockOK (4*285+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part286 : ∀ i : Fin 4, 4*286+i.val < 1636 → blockOK (4*286+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part287 : ∀ i : Fin 4, 4*287+i.val < 1636 → blockOK (4*287+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part288 : ∀ i : Fin 4, 4*288+i.val < 1636 → blockOK (4*288+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part289 : ∀ i : Fin 4, 4*289+i.val < 1636 → blockOK (4*289+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part290 : ∀ i : Fin 4, 4*290+i.val < 1636 → blockOK (4*290+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part291 : ∀ i : Fin 4, 4*291+i.val < 1636 → blockOK (4*291+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part292 : ∀ i : Fin 4, 4*292+i.val < 1636 → blockOK (4*292+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part293 : ∀ i : Fin 4, 4*293+i.val < 1636 → blockOK (4*293+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part294 : ∀ i : Fin 4, 4*294+i.val < 1636 → blockOK (4*294+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part295 : ∀ i : Fin 4, 4*295+i.val < 1636 → blockOK (4*295+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part296 : ∀ i : Fin 4, 4*296+i.val < 1636 → blockOK (4*296+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part297 : ∀ i : Fin 4, 4*297+i.val < 1636 → blockOK (4*297+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part298 : ∀ i : Fin 4, 4*298+i.val < 1636 → blockOK (4*298+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part299 : ∀ i : Fin 4, 4*299+i.val < 1636 → blockOK (4*299+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part300 : ∀ i : Fin 4, 4*300+i.val < 1636 → blockOK (4*300+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part301 : ∀ i : Fin 4, 4*301+i.val < 1636 → blockOK (4*301+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part302 : ∀ i : Fin 4, 4*302+i.val < 1636 → blockOK (4*302+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part303 : ∀ i : Fin 4, 4*303+i.val < 1636 → blockOK (4*303+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part304 : ∀ i : Fin 4, 4*304+i.val < 1636 → blockOK (4*304+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part305 : ∀ i : Fin 4, 4*305+i.val < 1636 → blockOK (4*305+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part306 : ∀ i : Fin 4, 4*306+i.val < 1636 → blockOK (4*306+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part307 : ∀ i : Fin 4, 4*307+i.val < 1636 → blockOK (4*307+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part308 : ∀ i : Fin 4, 4*308+i.val < 1636 → blockOK (4*308+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part309 : ∀ i : Fin 4, 4*309+i.val < 1636 → blockOK (4*309+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part310 : ∀ i : Fin 4, 4*310+i.val < 1636 → blockOK (4*310+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part311 : ∀ i : Fin 4, 4*311+i.val < 1636 → blockOK (4*311+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part312 : ∀ i : Fin 4, 4*312+i.val < 1636 → blockOK (4*312+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part313 : ∀ i : Fin 4, 4*313+i.val < 1636 → blockOK (4*313+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part314 : ∀ i : Fin 4, 4*314+i.val < 1636 → blockOK (4*314+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part315 : ∀ i : Fin 4, 4*315+i.val < 1636 → blockOK (4*315+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part316 : ∀ i : Fin 4, 4*316+i.val < 1636 → blockOK (4*316+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part317 : ∀ i : Fin 4, 4*317+i.val < 1636 → blockOK (4*317+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part318 : ∀ i : Fin 4, 4*318+i.val < 1636 → blockOK (4*318+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part319 : ∀ i : Fin 4, 4*319+i.val < 1636 → blockOK (4*319+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part320 : ∀ i : Fin 4, 4*320+i.val < 1636 → blockOK (4*320+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part321 : ∀ i : Fin 4, 4*321+i.val < 1636 → blockOK (4*321+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part322 : ∀ i : Fin 4, 4*322+i.val < 1636 → blockOK (4*322+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part323 : ∀ i : Fin 4, 4*323+i.val < 1636 → blockOK (4*323+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part324 : ∀ i : Fin 4, 4*324+i.val < 1636 → blockOK (4*324+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part325 : ∀ i : Fin 4, 4*325+i.val < 1636 → blockOK (4*325+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part326 : ∀ i : Fin 4, 4*326+i.val < 1636 → blockOK (4*326+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part327 : ∀ i : Fin 4, 4*327+i.val < 1636 → blockOK (4*327+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part328 : ∀ i : Fin 4, 4*328+i.val < 1636 → blockOK (4*328+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part329 : ∀ i : Fin 4, 4*329+i.val < 1636 → blockOK (4*329+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part330 : ∀ i : Fin 4, 4*330+i.val < 1636 → blockOK (4*330+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part331 : ∀ i : Fin 4, 4*331+i.val < 1636 → blockOK (4*331+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part332 : ∀ i : Fin 4, 4*332+i.val < 1636 → blockOK (4*332+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part333 : ∀ i : Fin 4, 4*333+i.val < 1636 → blockOK (4*333+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part334 : ∀ i : Fin 4, 4*334+i.val < 1636 → blockOK (4*334+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part335 : ∀ i : Fin 4, 4*335+i.val < 1636 → blockOK (4*335+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part336 : ∀ i : Fin 4, 4*336+i.val < 1636 → blockOK (4*336+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part337 : ∀ i : Fin 4, 4*337+i.val < 1636 → blockOK (4*337+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part338 : ∀ i : Fin 4, 4*338+i.val < 1636 → blockOK (4*338+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part339 : ∀ i : Fin 4, 4*339+i.val < 1636 → blockOK (4*339+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part340 : ∀ i : Fin 4, 4*340+i.val < 1636 → blockOK (4*340+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part341 : ∀ i : Fin 4, 4*341+i.val < 1636 → blockOK (4*341+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part342 : ∀ i : Fin 4, 4*342+i.val < 1636 → blockOK (4*342+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part343 : ∀ i : Fin 4, 4*343+i.val < 1636 → blockOK (4*343+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part344 : ∀ i : Fin 4, 4*344+i.val < 1636 → blockOK (4*344+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part345 : ∀ i : Fin 4, 4*345+i.val < 1636 → blockOK (4*345+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part346 : ∀ i : Fin 4, 4*346+i.val < 1636 → blockOK (4*346+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part347 : ∀ i : Fin 4, 4*347+i.val < 1636 → blockOK (4*347+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part348 : ∀ i : Fin 4, 4*348+i.val < 1636 → blockOK (4*348+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part349 : ∀ i : Fin 4, 4*349+i.val < 1636 → blockOK (4*349+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part350 : ∀ i : Fin 4, 4*350+i.val < 1636 → blockOK (4*350+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part351 : ∀ i : Fin 4, 4*351+i.val < 1636 → blockOK (4*351+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part352 : ∀ i : Fin 4, 4*352+i.val < 1636 → blockOK (4*352+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part353 : ∀ i : Fin 4, 4*353+i.val < 1636 → blockOK (4*353+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part354 : ∀ i : Fin 4, 4*354+i.val < 1636 → blockOK (4*354+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part355 : ∀ i : Fin 4, 4*355+i.val < 1636 → blockOK (4*355+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part356 : ∀ i : Fin 4, 4*356+i.val < 1636 → blockOK (4*356+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part357 : ∀ i : Fin 4, 4*357+i.val < 1636 → blockOK (4*357+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part358 : ∀ i : Fin 4, 4*358+i.val < 1636 → blockOK (4*358+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part359 : ∀ i : Fin 4, 4*359+i.val < 1636 → blockOK (4*359+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part360 : ∀ i : Fin 4, 4*360+i.val < 1636 → blockOK (4*360+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part361 : ∀ i : Fin 4, 4*361+i.val < 1636 → blockOK (4*361+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part362 : ∀ i : Fin 4, 4*362+i.val < 1636 → blockOK (4*362+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part363 : ∀ i : Fin 4, 4*363+i.val < 1636 → blockOK (4*363+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part364 : ∀ i : Fin 4, 4*364+i.val < 1636 → blockOK (4*364+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part365 : ∀ i : Fin 4, 4*365+i.val < 1636 → blockOK (4*365+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part366 : ∀ i : Fin 4, 4*366+i.val < 1636 → blockOK (4*366+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part367 : ∀ i : Fin 4, 4*367+i.val < 1636 → blockOK (4*367+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part368 : ∀ i : Fin 4, 4*368+i.val < 1636 → blockOK (4*368+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part369 : ∀ i : Fin 4, 4*369+i.val < 1636 → blockOK (4*369+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part370 : ∀ i : Fin 4, 4*370+i.val < 1636 → blockOK (4*370+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part371 : ∀ i : Fin 4, 4*371+i.val < 1636 → blockOK (4*371+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part372 : ∀ i : Fin 4, 4*372+i.val < 1636 → blockOK (4*372+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part373 : ∀ i : Fin 4, 4*373+i.val < 1636 → blockOK (4*373+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part374 : ∀ i : Fin 4, 4*374+i.val < 1636 → blockOK (4*374+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part375 : ∀ i : Fin 4, 4*375+i.val < 1636 → blockOK (4*375+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part376 : ∀ i : Fin 4, 4*376+i.val < 1636 → blockOK (4*376+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part377 : ∀ i : Fin 4, 4*377+i.val < 1636 → blockOK (4*377+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part378 : ∀ i : Fin 4, 4*378+i.val < 1636 → blockOK (4*378+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part379 : ∀ i : Fin 4, 4*379+i.val < 1636 → blockOK (4*379+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part380 : ∀ i : Fin 4, 4*380+i.val < 1636 → blockOK (4*380+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part381 : ∀ i : Fin 4, 4*381+i.val < 1636 → blockOK (4*381+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part382 : ∀ i : Fin 4, 4*382+i.val < 1636 → blockOK (4*382+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part383 : ∀ i : Fin 4, 4*383+i.val < 1636 → blockOK (4*383+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part384 : ∀ i : Fin 4, 4*384+i.val < 1636 → blockOK (4*384+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part385 : ∀ i : Fin 4, 4*385+i.val < 1636 → blockOK (4*385+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part386 : ∀ i : Fin 4, 4*386+i.val < 1636 → blockOK (4*386+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part387 : ∀ i : Fin 4, 4*387+i.val < 1636 → blockOK (4*387+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part388 : ∀ i : Fin 4, 4*388+i.val < 1636 → blockOK (4*388+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part389 : ∀ i : Fin 4, 4*389+i.val < 1636 → blockOK (4*389+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part390 : ∀ i : Fin 4, 4*390+i.val < 1636 → blockOK (4*390+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part391 : ∀ i : Fin 4, 4*391+i.val < 1636 → blockOK (4*391+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part392 : ∀ i : Fin 4, 4*392+i.val < 1636 → blockOK (4*392+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part393 : ∀ i : Fin 4, 4*393+i.val < 1636 → blockOK (4*393+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part394 : ∀ i : Fin 4, 4*394+i.val < 1636 → blockOK (4*394+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part395 : ∀ i : Fin 4, 4*395+i.val < 1636 → blockOK (4*395+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part396 : ∀ i : Fin 4, 4*396+i.val < 1636 → blockOK (4*396+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part397 : ∀ i : Fin 4, 4*397+i.val < 1636 → blockOK (4*397+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part398 : ∀ i : Fin 4, 4*398+i.val < 1636 → blockOK (4*398+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part399 : ∀ i : Fin 4, 4*399+i.val < 1636 → blockOK (4*399+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part400 : ∀ i : Fin 4, 4*400+i.val < 1636 → blockOK (4*400+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part401 : ∀ i : Fin 4, 4*401+i.val < 1636 → blockOK (4*401+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part402 : ∀ i : Fin 4, 4*402+i.val < 1636 → blockOK (4*402+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part403 : ∀ i : Fin 4, 4*403+i.val < 1636 → blockOK (4*403+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part404 : ∀ i : Fin 4, 4*404+i.val < 1636 → blockOK (4*404+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part405 : ∀ i : Fin 4, 4*405+i.val < 1636 → blockOK (4*405+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part406 : ∀ i : Fin 4, 4*406+i.val < 1636 → blockOK (4*406+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part407 : ∀ i : Fin 4, 4*407+i.val < 1636 → blockOK (4*407+i.val) := by
  dsimp only [blockOK]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem block_part408 : ∀ i : Fin 4, 4*408+i.val < 1636 → blockOK (4*408+i.val) := by
  dsimp only [blockOK]
  decide +kernel

theorem block_parts (q : Fin 409) : ∀ i : Fin 4, 4*q.val+i.val < 1636 → blockOK (4*q.val+i.val) := by
  fin_cases q
  · exact block_part0
  · exact block_part1
  · exact block_part2
  · exact block_part3
  · exact block_part4
  · exact block_part5
  · exact block_part6
  · exact block_part7
  · exact block_part8
  · exact block_part9
  · exact block_part10
  · exact block_part11
  · exact block_part12
  · exact block_part13
  · exact block_part14
  · exact block_part15
  · exact block_part16
  · exact block_part17
  · exact block_part18
  · exact block_part19
  · exact block_part20
  · exact block_part21
  · exact block_part22
  · exact block_part23
  · exact block_part24
  · exact block_part25
  · exact block_part26
  · exact block_part27
  · exact block_part28
  · exact block_part29
  · exact block_part30
  · exact block_part31
  · exact block_part32
  · exact block_part33
  · exact block_part34
  · exact block_part35
  · exact block_part36
  · exact block_part37
  · exact block_part38
  · exact block_part39
  · exact block_part40
  · exact block_part41
  · exact block_part42
  · exact block_part43
  · exact block_part44
  · exact block_part45
  · exact block_part46
  · exact block_part47
  · exact block_part48
  · exact block_part49
  · exact block_part50
  · exact block_part51
  · exact block_part52
  · exact block_part53
  · exact block_part54
  · exact block_part55
  · exact block_part56
  · exact block_part57
  · exact block_part58
  · exact block_part59
  · exact block_part60
  · exact block_part61
  · exact block_part62
  · exact block_part63
  · exact block_part64
  · exact block_part65
  · exact block_part66
  · exact block_part67
  · exact block_part68
  · exact block_part69
  · exact block_part70
  · exact block_part71
  · exact block_part72
  · exact block_part73
  · exact block_part74
  · exact block_part75
  · exact block_part76
  · exact block_part77
  · exact block_part78
  · exact block_part79
  · exact block_part80
  · exact block_part81
  · exact block_part82
  · exact block_part83
  · exact block_part84
  · exact block_part85
  · exact block_part86
  · exact block_part87
  · exact block_part88
  · exact block_part89
  · exact block_part90
  · exact block_part91
  · exact block_part92
  · exact block_part93
  · exact block_part94
  · exact block_part95
  · exact block_part96
  · exact block_part97
  · exact block_part98
  · exact block_part99
  · exact block_part100
  · exact block_part101
  · exact block_part102
  · exact block_part103
  · exact block_part104
  · exact block_part105
  · exact block_part106
  · exact block_part107
  · exact block_part108
  · exact block_part109
  · exact block_part110
  · exact block_part111
  · exact block_part112
  · exact block_part113
  · exact block_part114
  · exact block_part115
  · exact block_part116
  · exact block_part117
  · exact block_part118
  · exact block_part119
  · exact block_part120
  · exact block_part121
  · exact block_part122
  · exact block_part123
  · exact block_part124
  · exact block_part125
  · exact block_part126
  · exact block_part127
  · exact block_part128
  · exact block_part129
  · exact block_part130
  · exact block_part131
  · exact block_part132
  · exact block_part133
  · exact block_part134
  · exact block_part135
  · exact block_part136
  · exact block_part137
  · exact block_part138
  · exact block_part139
  · exact block_part140
  · exact block_part141
  · exact block_part142
  · exact block_part143
  · exact block_part144
  · exact block_part145
  · exact block_part146
  · exact block_part147
  · exact block_part148
  · exact block_part149
  · exact block_part150
  · exact block_part151
  · exact block_part152
  · exact block_part153
  · exact block_part154
  · exact block_part155
  · exact block_part156
  · exact block_part157
  · exact block_part158
  · exact block_part159
  · exact block_part160
  · exact block_part161
  · exact block_part162
  · exact block_part163
  · exact block_part164
  · exact block_part165
  · exact block_part166
  · exact block_part167
  · exact block_part168
  · exact block_part169
  · exact block_part170
  · exact block_part171
  · exact block_part172
  · exact block_part173
  · exact block_part174
  · exact block_part175
  · exact block_part176
  · exact block_part177
  · exact block_part178
  · exact block_part179
  · exact block_part180
  · exact block_part181
  · exact block_part182
  · exact block_part183
  · exact block_part184
  · exact block_part185
  · exact block_part186
  · exact block_part187
  · exact block_part188
  · exact block_part189
  · exact block_part190
  · exact block_part191
  · exact block_part192
  · exact block_part193
  · exact block_part194
  · exact block_part195
  · exact block_part196
  · exact block_part197
  · exact block_part198
  · exact block_part199
  · exact block_part200
  · exact block_part201
  · exact block_part202
  · exact block_part203
  · exact block_part204
  · exact block_part205
  · exact block_part206
  · exact block_part207
  · exact block_part208
  · exact block_part209
  · exact block_part210
  · exact block_part211
  · exact block_part212
  · exact block_part213
  · exact block_part214
  · exact block_part215
  · exact block_part216
  · exact block_part217
  · exact block_part218
  · exact block_part219
  · exact block_part220
  · exact block_part221
  · exact block_part222
  · exact block_part223
  · exact block_part224
  · exact block_part225
  · exact block_part226
  · exact block_part227
  · exact block_part228
  · exact block_part229
  · exact block_part230
  · exact block_part231
  · exact block_part232
  · exact block_part233
  · exact block_part234
  · exact block_part235
  · exact block_part236
  · exact block_part237
  · exact block_part238
  · exact block_part239
  · exact block_part240
  · exact block_part241
  · exact block_part242
  · exact block_part243
  · exact block_part244
  · exact block_part245
  · exact block_part246
  · exact block_part247
  · exact block_part248
  · exact block_part249
  · exact block_part250
  · exact block_part251
  · exact block_part252
  · exact block_part253
  · exact block_part254
  · exact block_part255
  · exact block_part256
  · exact block_part257
  · exact block_part258
  · exact block_part259
  · exact block_part260
  · exact block_part261
  · exact block_part262
  · exact block_part263
  · exact block_part264
  · exact block_part265
  · exact block_part266
  · exact block_part267
  · exact block_part268
  · exact block_part269
  · exact block_part270
  · exact block_part271
  · exact block_part272
  · exact block_part273
  · exact block_part274
  · exact block_part275
  · exact block_part276
  · exact block_part277
  · exact block_part278
  · exact block_part279
  · exact block_part280
  · exact block_part281
  · exact block_part282
  · exact block_part283
  · exact block_part284
  · exact block_part285
  · exact block_part286
  · exact block_part287
  · exact block_part288
  · exact block_part289
  · exact block_part290
  · exact block_part291
  · exact block_part292
  · exact block_part293
  · exact block_part294
  · exact block_part295
  · exact block_part296
  · exact block_part297
  · exact block_part298
  · exact block_part299
  · exact block_part300
  · exact block_part301
  · exact block_part302
  · exact block_part303
  · exact block_part304
  · exact block_part305
  · exact block_part306
  · exact block_part307
  · exact block_part308
  · exact block_part309
  · exact block_part310
  · exact block_part311
  · exact block_part312
  · exact block_part313
  · exact block_part314
  · exact block_part315
  · exact block_part316
  · exact block_part317
  · exact block_part318
  · exact block_part319
  · exact block_part320
  · exact block_part321
  · exact block_part322
  · exact block_part323
  · exact block_part324
  · exact block_part325
  · exact block_part326
  · exact block_part327
  · exact block_part328
  · exact block_part329
  · exact block_part330
  · exact block_part331
  · exact block_part332
  · exact block_part333
  · exact block_part334
  · exact block_part335
  · exact block_part336
  · exact block_part337
  · exact block_part338
  · exact block_part339
  · exact block_part340
  · exact block_part341
  · exact block_part342
  · exact block_part343
  · exact block_part344
  · exact block_part345
  · exact block_part346
  · exact block_part347
  · exact block_part348
  · exact block_part349
  · exact block_part350
  · exact block_part351
  · exact block_part352
  · exact block_part353
  · exact block_part354
  · exact block_part355
  · exact block_part356
  · exact block_part357
  · exact block_part358
  · exact block_part359
  · exact block_part360
  · exact block_part361
  · exact block_part362
  · exact block_part363
  · exact block_part364
  · exact block_part365
  · exact block_part366
  · exact block_part367
  · exact block_part368
  · exact block_part369
  · exact block_part370
  · exact block_part371
  · exact block_part372
  · exact block_part373
  · exact block_part374
  · exact block_part375
  · exact block_part376
  · exact block_part377
  · exact block_part378
  · exact block_part379
  · exact block_part380
  · exact block_part381
  · exact block_part382
  · exact block_part383
  · exact block_part384
  · exact block_part385
  · exact block_part386
  · exact block_part387
  · exact block_part388
  · exact block_part389
  · exact block_part390
  · exact block_part391
  · exact block_part392
  · exact block_part393
  · exact block_part394
  · exact block_part395
  · exact block_part396
  · exact block_part397
  · exact block_part398
  · exact block_part399
  · exact block_part400
  · exact block_part401
  · exact block_part402
  · exact block_part403
  · exact block_part404
  · exact block_part405
  · exact block_part406
  · exact block_part407
  · exact block_part408

theorem block_checks : ∀ i : Fin 1636,
    atBlock (i.val+1) = atBlock i.val + segment (64*i.val) 64 := by
  intro i
  have h := block_parts ⟨i.val/4, by omega⟩ ⟨i.val%4, Nat.mod_lt _ (by decide)⟩
  have he : 4*(i.val/4)+i.val%4 = i.val := Nat.div_add_mod _ _
  change 4*(i.val/4)+i.val%4 < 1636 → blockOK (4*(i.val/4)+i.val%4) at h
  rw [he] at h
  exact h i.isLt

set_option maxRecDepth 18000 in
lemma block_correct (i : ℕ) (hi : i ≤ 1636) :
    atBlock i = Nat.count Nat.Prime (64*i) := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have h := block_checks ⟨i, by omega⟩
    change atBlock (i+1) = atBlock i + segment (64*i) 64 at h
    rw [h, ih (by omega), Nat.mul_succ, segment_correct (64*i) 64 (by omega)]

def lookup (x : ℕ) := atBlock (x/64) + segment (64*(x/64)) (x%64)
lemma lookup_correct (x : ℕ) (hx : x ≤ 104730) : lookup x = Nat.count Nat.Prime x := by
  have decomp := Nat.div_add_mod x 64
  rw [lookup, block_correct _ (by omega), ← segment_correct _ _ (by omega), decomp]

theorem prime_count_at_least_10000 : 10000 ≤ Nat.count Nat.Prime 104730 := by
  rw [← lookup_correct 104730 (by norm_num)]
  decide +kernel

private def witnessCodeGroups : Array (Array ℕ) := #[
#[0x6000000000000000000000000000002000000000000000000000080000000000000,
  0x8000000000000000000000400000000000000000000000020000000800000000000000000000000,
  0x6010000000200000008000000000002000000200000000000000080000000008000,
  0x80000006000020180001000000000000000000000000000000000000000,
  0x20000c000000080000000000000000200000000000100800000000000100400000000000000c0,
  0x100000002000000080000000008000000000000000000000000000000000180000000000000,
  0x80000000000000000000000000000000000000000000000000000000000000000000000000,
  0x60000002800000000000001000000000000000800000000000000000000020000200000000060,
  0x8000000200000000000080000002000000000000000000000300000000000000,
  0x800000000000000000000000000000000000020100000008000000200000000000000,
  0x600000000000000001000000000000001000008020,
  0x2000000180000000008000080000002000000000000000008000000000002000000,
  0x4000000000000006000000000000000000000000001000000000000000000000020,
  0x800000000000000000000000000001800008020000200000000000000000000000000,
  0x600002000000000200000000000180000000000000000000000000000,
  0x6010000000400004000000000000000000000100000000008000000c000000080000800000000],
#[0x8000000000000000000000000000000000000000000018080000000000020000000404000000000,
  0x2000000000600000008000000a00002008000,
  0x4000000000000000000000000000000000000,
  0x800000000000200000000000000600000028060000001000000100,
  0x100000000030000000000000000000000000000000000000200000000000,
  0x800000000000000000000020000000002000000100000000000000000000000000000,
  0x400000000000000000000000000000003800000000000000000000000,
  0x180000000008000000000000008000000000000000000000000000000000080400000000000,
  0x20000000000000000080001000000000000001800000000080000006000060000000800000000,
  0xc00000000000000000000000000000000000000000000000000000000000000000000040,
  0x200000000000000600000000000180a00002000000000000000000000000000000018000,
  0x80300002800000000000000000000000000001000000020000000000000000000000000000000,
  0x800000000000000000000000000000000000000000000000000000000800000000000,
  0x28000000000000000000000400000000000080200002028000080000002000000,
  0x80000000000000000000000000000000002000000000000000000000000000000000000000,
  0x1800000000000203800000000000000000000000000000800008000000200000000000],
#[0x10000000000000000000000400000000000000400000008000000000008000000,
  0x40000c0000000008000000000000000000060,
  0x18020000000000000000000200000000060000000000000000000000000000000000000000010000,
  0x200000000000080000006000000000000006008000000000000000000180000000008000,
  0x6000000000800000000000000000000000000000c000000,
  0x8000000600000008000000000000000000000c0000000000000020000400000008000,
  0x6000000180000000000000000000000018000001600002000000,
  0x80000000002000000000000000000000200000000000000000000000000000000001000000000,
  0x20000200000000060000000000000000000000000000000000002000000000000000000000000,
  0x2000000000000000008000100000000000000080000000000000000600000000000,
  0x40000000004000000000001000000000000004000000040100000000000000080000006000040,
  0x8000000000000000000000000c00000000000500000000000000000a0,
  0x20000400000018000000000800000020000a000000000000000008000,
  0x380000000000000000000000000000000000002000000000001000000000,
  0x800000000000000000000000000000000000000000000000000080000000000000000,
  0x28000000200000000000000600000000020001a000000000000000000000000000000000000],
#[0x40000000000000000000000006000000000001800000000,
  0x800000000000000000000000000000000028000000000000000000000000000000040,
  0x81000010008000000000000000000000000004000000000000000000000000800000000000,
  0x180000000000000000000800000020180000000000000000000000000000000001800000000,
  0x40000000000000000000001000000000000600800000000000000800000000000000000018020,
  0x400000000000000000004000000000000000000000000400000028000000000000000000,
  0x60000000800000000000000800000000080000000000000000000000000080000000004000040,
  0x8040000000000010000000000000010020000000000000000000201000000080000202000000000,
  0x200000000000000000000000000000000e00010000000000000000000000000200000000000,
  0x4000020000000000000000000000000000000100000000000000000000000000000,
  0x600800000060000000000000000000000000018000000600000018000000000000000000,
  0x600000000000100400000000000000000000010000000000000000000000000000010000,
  0xa0000000004000000000000000000000000000000000000300000000000000,
  0x8000000000000000000000001800000000000000000000000000000800000100000000800030000,
  0x80000002008000000200000008000080c00000000000000200000000000000000000000000,
  0x80000000000000100000000000000000000000000000000000000000000000000000000000],
#[0x10000000000000000000000002000000080000000000000000000000000000000000000000040000,
  0x20000000001000000000000000000000000000000000000000001a000000000000000000000,
  0x800000000000200800000000000a0080000002000000000004006000000000000802000000,
  0x40000000000000000000000000008000000000000000000000000000000000000400000000020,
  0x1000000000000000000000000000000000000000000000c00000000000000000000000000,
  0x100000000000000200000000000020000000000000000000000804000000,
  0x800008020000200000008000000000000000020000000000000000,
  0x18000001200000000000000001800000000000000000018000000a000000000000002018000,
  0x2800000080000000000000000000000000000000000000000000060000000000000000,
  0x0,
  0x8000000c00002038000080000000000000000000000000000000000000000000000000000000000,
  0x20000a0000000000000020,
  0x400000000000000000000000120000000000000000000000000000000,
  0x1800000000000c00000000000000001000000000000c000000,
  0x8000000000000000000000000000000000000000000000000100a000000300000000000060,
  0x80000004000000080000008020000000000000008000000e0000600000000000000000000018000],
#[0x80000000008000080000000000000000000000000000000000000000000000000000000000,
  0xa0280002000000000000000000000080000000000000000000000000000000,
  0x60000000800000020000000000000000000201800000060000000000000060000000000000000,
  0x28000080000000000000000600000000000200000000000000,
  0x1000000000000003004000000000000000000000300000002000000080000002000000,
  0x10040000000000000000000000000000000000000000000000000000000000000000400000010040,
  0x100000004000000000000000000000,
  0x1000000000000000000000000000000000000000100000000000000000000002000000,
  0x60000200000020000000000000000020000000000008060000600800038000000200800000000,
  0x2000000000000000000000000000000000000000000000000000000000000000000,
  0xc000000000000000000000000000000000000000000000000000,
  0x4000000000000600000000000000000000000040000001800000000000000000000000,
  0x8000000000000000000200000000000000000000000000000000000000000000,
  0x800000000000000000000000080000006000000000000000000000000000000000020,
  0x28000000000000018000000000000000020000003000000000000200000000000000000000000000,
  0x38000000000000000000000000000000000000000000000000001400000000000],
#[0x80000000000000000000000000000000000000000000000000000000000000000000000000,
  0x28060000001800000020000000000008000000000000000000000600000000020000000000008000,
  0x400000018000000600000068000000000002008000000000000008000000000006000000,
  0x120000000012000000000000000000060000001000000000100000000000000000004800000000,
  0x70000000000000000000000000000000000000000000000000000000000000000,
  0x800000000000000000000000000000000000000000000000004000000000000000000000,
  0x600006000000180e000000080000000000020100000000000000000000000000000,
  0x200000000000000000000018000000000000008000000003800000000,
  0x8000000000002000000080000000000000000800000000000100000002000000000000002008000,
  0x40000000000000000000001004000000000000000000000000000004000000000000000000000,
  0x1000000000060000601800000000000000000000000000001800000000000404000000000,
  0x38000080000000018000000000000000000000000000000000000600000000000000c00000000000,
  0x80001000000060180000000000020080000000000000000000000000000000000002000000,
  0x1000000000000000000000080000200000008000000000800000000,
  0x40000000000000000000000000000048000000000008000000000000008000000000000000000000,
  0x0],
#[0x60000000000010000000600800000000000000000000020000000000000000000000000000000,
  0x8000000000000000000000000000000000000a0000001800008000000a000000,
  0x10060000000000000000000001000000000000000000000000000401000000000000a0,
  0x40000000000000000000000600000000000000000000000000000a00000000000,
  0x200000000000000000000000000000000000000000000000000000000000000000000000,
  0x40000000004000000000000002000000400000004000000000001000000000100000000000020,
  0x800008000000000000008020000003800000020000200000000000000001800000000,
  0x200000008000200000000000000000000006000000,
  0x20000000000000000280002000000020000000000000000080000800000000000000800000000,
  0xc0000400000000000000000000000000000000000000040000000000000000,
  0x400000000000000400000000000000000000000000000000000000000,
  0x20000000800000000100000000000000000000000000000000000000000000100000000000040,
  0x600000000000000000000000000000000000008000000000000008020000000000000020,
  0x80000008000000000000000000000000000000000000000000000000000000200000000000,
  0x18000000000000000000000000000000000020000000016000000000000000000000,
  0x2000000000000a00000000000000000000000000000000000000000],
#[0x18000000200000000000000000004000000000000006000000000000000000000,
  0xa00000008000000000000000020000e0180000800000000000000000000020000000000000000,
  0x4000000000c0000000800000000000600000000000000000000000000000a00000000000,
  0x380000000000000000400000000000180000000000000000000000000000000000004000000,
  0x8000000000000000000000000000000000000000000000000060000000000000000,
  0x200000000000000000000000000000000000028000000400000000000000000004000000000c0,
  0x8040000000000000000000000000000000000000200000000000000000000000000,
  0x180000002000020000000002000060000000002000000080000000000000000001000000020,
  0x20000000000000040000200000020000000000000008000000200000008000,
  0x8000000000012000000000000000000000000000000000000000000000000000000000000000000,
  0xc0000004800000000000000000000000300000004000000000000000000000000002000000000,
  0x400000000000000400000010000000000000000000000000000000000,
  0x8000000300000004040000000000000000000000000000000000000400000000000,
  0x380000000008000000000006000000180600000000000000a000000,
  0x10000000000000000040000200000008000000000000000000000200000018000000000000008000,
  0x400000018000080000000000000100000004000000001600000000000000e00002000000],
#[0xc000000000000000000000000e000000000000000000000000000000000000000000000000000,
  0x8000000000000000000000000000008000000000800000000000000000000080000000000000080,
  0x4000000000000000000000000200000008000000000000000000000000002000000,
  0x58000400200000000000000000000000000080e0000601800000000000e0080000002000000,
  0x220000000000000000000000000000000000000000000020000000800000000000001800000020,
  0x58000000000000000000000000000000000000000000000000480000000000000,
  0x2000000000400005800000000000000000000060,
  0x8000000000000000000000000000000000000a0000000000000040000000000000000,
  0x40000000000000000000000000002018000000000000000000000000000000000000000000000000,
  0x600000000000000080000002000020000000000000060000000800000000180000000000000,
  0x100000000000000000000000008000080000000000000280000000000000080e0,
  0x2000000180000000000000000000000000000000200000000000200000000000000,
  0x12000000000000000000000000000000000000000000000000000000000000000000,
  0x28000000001800010000000600000000000000000000000000001000000000000000000000000000,
  0x30000100000000028000000000000010000000000000000000000000000000000,
  0x80000000000000480000000000000000000008000000000000004000000],
#[0x8040000000000000080000000000000000000201800008000000001800000020000001800040000,
  0x2010000000000000000000000000000000000,
  0xc0200000000000000000000000000000000002800000000080000000000000000000000000020,
  0x3000000080001000000000000000000000000000,
  0x8000000000000000000000000000000000000a0000000000000000000000000000000000a020000,
  0x20000001000000000000c0000000002000000000000000000000000000800000000,
  0x28000000000000000000000001800018000000600000008000000000000008000000008800008000,
  0x18000000000000000000280000000000000100400000000000000000000040000,
  0xa0000000000010000000000000000000000c0,
  0x800000000000000000000000000,
  0x380000000000000,
  0x20000000800000000000000000000000000000000000000000000002000000,
  0x380e0000000000038060000000000018000000000000000000000001800000000000000000000000,
  0x80a00006000000000000000000000000600000038000080000000000000,
  0x480000000000020000000000000000,
  0x10000000001000020000000000000000000000000000000020000000000000000],
#[0xa00008000000000000000000000100000000000000000000000000000000800000000000,
  0x4000000000000000000000000000000000000000000000000000,
  0x2000020000000000000000000000001000000000000000000000000000001000000000,
  0x8000000000000000000080000006000000080a00000018000000000000008000080000000000000,
  0x1806000000000000000000000000000800000000,
  0xe00000000000000000000000020000200000018000,
  0x8020000000000018000000000000008000000000000000000000000a00000000000,
  0x300000000000000200000000000000000c000000,
  0x801000030000000000000000040000000000000020000000000000040000000000008000,
  0x38000000e00000000000080000000000000000000000000000080000000000000000000000000000,
  0x800000020000000000000020180000002000000080001800000000000000002000000,
  0x30000000000000000000000000000010000000c00000000000900c0,
  0x10000000000000000000000000000000000000400000000000,
  0x100000000000040000000000000180,
  0x20000000001000000000000000000000000000000000000000000000000000000,
  0xa00000000000000000000008000000000008010000000000004000000000000000000000],
#[0x8000380000000000000001a000000080000000000000000000000000000000000000000020,
  0x20000c00000000020000000000030000000000000038060000600000000000000000000000000,
  0x8000000000000000000000000004000000000000000000000000600000000000000000006000000,
  0x20180000000000000080000000000000000007800000000100000002000000000000000000000,
  0x400000000000000000000058000001600000000000000000000000000000400000000000,
  0x28000000000000028000000000000000000000a00000000000000000000000000000000010010000,
  0x400000006000000000a000000000000000000000,
  0x8000000005000000000000200000000000000000000000000000600000000000000001800000000,
  0xa00000000000000a000000000000006000000080200000000000000200000000000,
  0x808000000080000000000000080000000000000000000000000000000000000000000,
  0x1800000000000000000000000000001000000040000000000000020000000000000000,
  0x20000000000000000000000000000000000000000000000000001400000000000,
  0x2000000180000000000000000000000000000000000000000000000000000000000,
  0x18000000200000000000000002800000000000000800008000000000000000000000000000000020,
  0x600000000000000200000000000100200000000000000000000000000000000000000000,
  0x600000000000000a0000002800000000000000000000000000001800000000380000000000020],
#[0x1000000000000000000000000000000000058040000000800018000000000000000060,
  0x4000000100000000000000000400000000000000000000000000,
  0x100000000000000300000000000000000000000000000000000000000000280000000000000,
  0x80000000000000000000c00000000000000001000000000000c00000000000,
  0x8000000200000000000000000000000000000000000000000000000000000000,
  0xe0080000800000040200000000000140000000000000000000000002000000000000000000000,
  0x401a00000018000000000000000000000000002000000080e0000000000008020000000000000020,
  0x300000000008000000000002000000000a00000000000000000000008000,
  0x20000a0000000000000000080000000000000000000002000000000000006000000,
  0x800008080000000000000000,
  0x400000000000000000000000000000000000000000000000000048000000000000000000,
  0x50000000000000000040000001000000000000000000000100000a0000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000001000018000,
  0x18000000000002000000000000000000000000600002000000000000000010000000000004000000,
  0x806000000300000000000000000000000000060000000000000000,
  0x800000000000000000000000000000000000000000200000000000000000000000000],
#[0x16000000000000000000000000000000000000000000000000000080000002000000,
  0x100000000000000120000003000000000000000000000000000000000000140,
  0xc0000000000030000000000000000000,
  0x20000000000000000000000000000000000000000000000000180400000000000000200000000000,
  0x20000000000000000000000002000000080000008000000000000000000000000000000000060,
  0x600002000000000000000040000000000000000000480000000000000000a0000000000000020,
  0x10000000001000010000000001000000020000000800000020000a000000080000000028000,
  0x180000000000000000001000000040000000000000000000000000000000000000000000000,
  0x80000005800000000000001800000000001c01000000000000000000000000,
  0x800000000000000400000010000000000000040000000000000000000300000000000000,
  0x800000000000000002000000000000000000000000000000000000000000000000000,
  0x8000000002000000020000000000000000000800000000000000000000000000,
  0x200000000000000200000000000080200000038000000000002000000000000000008000,
  0x3800000000000200000000000000000000008000000e0000003800000000000000002000000,
  0x600000000000000400000010040000000000000000000000000000000000200000000060,
  0x18000000000002000000000000000000000080600000000000000000000000000080000000008000],
#[0x8000000000000000000000000001000000000000000000000020000000000000020,
  0x1000000120000000000000000000000000000000000000000010000,
  0x30000000000004000000000000000000000000000000000000000000000000000000000006000000,
  0x40000000000000000000000004000000000000010000000000000000000000,
  0x80000000008000180000006000000000000006018000080200000000000000e0000000000030000,
  0x180600002018000380000000000000000000000000000000000000000000000000000028000,
  0x180000000000000000000000000000000000000000000000000002000000,
  0x200000000000,
  0x200000000000000200000018000000000000008050000000000000000000,
  0x2000000000000000000000080300000000000000380000000000000000000000000100,
  0x20000400000000000000000000000000000200000000000000000000000000000000000000000,
  0x200000000000000000200000010000080000000000000000800008010000,
  0x60080000800000000000000000000000000000000000000000000000000120080000000000000,
  0x60000a000000000000000000000080600000018000000c00000000000000000000000000000a0,
  0x600000000000000000000000000000000006000000180000000000000,
  0x6800000000000000006000000000001800000060000000000000000],
#[0x20000000000000000000000003000000040000000000000000000000000000000000000000000000,
  0x400000010000000400000000000000000000000000000000000040000,
  0x2000000080000000000000000000000000000000000000000000000a000000000000000000000,
  0x1800000000000000000000000000001800000000000000000000000000000000000000,
  0x18000180000016038000000000000000000001e00000000000000200016000000180200000000000,
  0x80002800000000000000800000020000000000000180000000000000000000000000000000,
  0x40000000000000000000003000000000000000000000000000000000000000000000000000000,
  0x1200000008000080000000000000000000000000000000000000000000000000000000000,
  0x100000000000000300000000000000000000000000000000000010000000,
  0x10000000000000000000000400000000000000401000000000000000000000000,
  0x6000000000000000000000000000000028000,
  0x60000000000000000180000000000000000003000000000100000006000000,
  0xa00800008000000000000008060000005000000000000000000008000000000000000000,
  0xc000000000000000000000380000000038000000000000000000,
  0x2000000000000002000040000000000000000000000800000000080000000000000,
  0x200000000000000000000000000000000000020000000000000000000],
#[0x30000680000000000000000000008000000000000000000000580000000000000700000000000000,
  0x12000000000000000000000300800000000000000c000000,
  0x100000000000000000000000000000000000000000000000000000000050000000000000000000,
  0x200000000000000000000000000000000000050000000000000000000000600000000000,
  0x2000000180000000000000000000000000000080c000000000000000000000,
  0x280a0000001800000000000000000000000000200000000000000e008000000000002000000000a0,
  0x100000000000000000000000028000000000000000000,
  0x1806000000000000000000000100000000000000000000000000000000008000000000,
  0x4000000000000000000000000c0000000000000000000003800000000000600000010000,
  0x400000000000000000000000000000000000000000000000000000000000000000000040000,
  0x40000000000000000000000000000000000000000000040000000000000000,
  0x20000003000000000000000000008000000200000000000,
  0x200002000000000000004000000200000000000000100000000078000000000002000000,
  0x20000000000000060180000000000000000000002000000000000006000020080000000000000,
  0x20000000000000020000000000000020000000000000000001003800038000,
  0x80000000000000000200000000000000000000000000000000000000000000000000018000],
#[0x4000000000000000000000000e000000000000000000000000001000000080,
  0x400000000000000000000040000000c00000000000000000000000000,
  0x2000000000000000000000000000000400000000000100000000000000000000000000000,
  0x4000000000000000000000040000000000000000000000000000000000000000000000,
  0x40000004000000000000005000000000000005000000040000000000000040000000000000000,
  0x8000000200002000000280000000000000000600000000000000000010000000,
  0x2000000000002800000000000000000000000280000000000000000000000000000,
  0x160000000000000000000001800000000000000000000000,
  0x200000000000000000000000000000000006000000000000000000000000000000008000,
  0x8000000000000000000000000000000000000000a000000000000000000000000000002000020,
  0x20000000002000000140,
  0x20000000800000000000000000000020000,
  0x80000000000040000000000000020000000000000000000000000000000280000000000000,
  0x20000000000000040000000000000000000800000000000,
  0x18000080000002028000000600000000000000000000000000000000000000000000000002000000,
  0x18000000600000000020000a008000080a0000a0000000000000000080000000000000],
#[0x400000000000000600000010000000001800000040,
  0x180400000000000000000000000000,
  0x4000000000000000000000000,
  0x10140000000000000000000000000000000000000000000180000000000000000,
  0x2800000000000001800000000000000800000000000002000000000000c000000,
  0x2000000000000000000040,
  0x8060000000000000000000000000000000000600000000000000000000020040,
  0x80600000000000000e00000000000000200000000000180000000038000000e00000000000,
  0x200000000020000000000008000000000000000020000a0480000000000000400000006000000,
  0x200000000000000000000008000000001000000000000000000000000000000000000000,
  0x2000000080000000000000000200000008000000200000000000000000004000000,
  0x100000000000000000000016000000000000000000000000000000000000000000000000060,
  0x800000000000000000000000000000001000000000000000c0000000000000000000001000000000,
  0x180000000000000000000000018000180000000000000000000000000000000600000000000,
  0x280004000000000000000000000000000000000000000000000000000000000001806000000,
  0x48060000000000000000000000000000000000000000020000000000000030000000000000000000],
#[0x2800000000000e000000000000002000000000000002028000000000000000000000000000008000,
  0x20000000000000000000000000000000000001800000000000000806000000,
  0x1000000000000000000000000000200000000000000000800000000000000000000000,
  0x280000000000000100000000000000000000000000000000200000000000000000000000000,
  0x14000000000000000000000300000000000000000000000000080200000000000000,
  0x800000000000000000000000000000000000000000000000000000000000803000000000,
  0x8000080000000000000100000000000000000600000000000,
  0x808000000000000000000000080000800000000000000000000000000000000000020,
  0x8000000000000040040000000000000000000800000000000,
  0x28000000200000000000000200000000000000000000000000180000018018000,
  0x40000000800000060000000002000000080000800000000000000000000020,
  0x48000000000000000000000000000000000000000000000000000000000000000001001000010000,
  0x480000000000000000400000000000000000000000000,
  0x200000000000000000000000000000000000000000000,
  0x1000000000000000000000040000400000000000000000000048080,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000],
#[0x100000804000000000000000000000000000000000020000001800000000000000000000000,
  0x20000600800000000000200800000000000200000000000001000000000040,
  0x3800000000000e00000000000000e000000000000002018000000000000000000,
  0x20000001800000000000001802000000000003000000000000000010000000000000002000000,
  0x200000000000000000000020000000000000018000000000000000000000000800000000,
  0x200000000000000000000020000000000000000000000000002018000000000000000000,
  0x1000000140000000000000000000000000000000200000000000000000000002000000,
  0xc0000000000010000000000000000000000000000000000000000000000000000400000000000,
  0x18000000c00000000000000000000000000400000000000000000000000000000200000000000000,
  0x6000000000003000000000000001800000000000000000000000300000000000000,
  0x400000000000000000000040000000000000000060000600000000000,
  0x8000000000000018000000000000018000000000000000000001800000000000000000000000000,
  0x2800018000000000000008000000001800050020000a0,
  0x20000000000000000000000000000000000000000000000000000000000040000000800000000,
  0x8000000000000000000000000200000000000000000000000000000000000000000,
  0x5000000000000c000000000000000000000080200000000000000e000000],
#[0x1204800060000000000000000000000000000000000000000000030000,
  0x70000000000000028080000000000000000000e000000000c00000000000000000000000000,
  0x200000000000000080000000000000000000000000000,
  0xc00000000000000000000000000000000000000000000801000000000000000000000080,
  0x200000018000180000000000000000000000008000,
  0x80000002000000000000000000000000000006000000080000000000020180000006000000,
  0x40000000000000000000001800000020000000000000000000200000000000,
  0x1800000000000c000000000000004000000100000000088000000000006000000000000000000000,
  0x1800000000000001000000000000000000028000000001800010000000c0000000000000000,
  0x20000000000000000000000000000000000000000000020000000000000000000000000000000000,
  0x300000000000000000000000000000000800000000000000000000000000000000000000000,
  0x2000000000000000000000000,
  0x200000000000000000000000800000000000000800000060000000000008000000000000000200,
  0x200000000000000000000000000000000000000000000000000000000000a00000000000,
  0x20000000000000000080000000000000080000000000000000004800000000,
  0xa0000000000008020000000800000000000000000000000001400000000000000200000000000],
#[0x400000020000000000004000000000000000000000000000000008000000200004000000,
  0x6800000000100000000000000000000000000000000000000000020000000000000000,
  0x160000000000000000000000000000000000000000000000000000000000000000200000000000,
  0x1600000000000000800000000000000000004000000400000000000000000000000000000,
  0xc0000000000000000000000000000000000002000000000000000010000000,
  0x400000000000000600000060000000000000000000000000000000000000000000000000,
  0xc000000000000000000000000400000000000000000000000000,
  0x60000000000000020000000800000000000000002000000000002000000000000007000000040,
  0x6000000000a0000a01800028000000600000048000000000800000140000001800000000,
  0x8000000000006000000000000000000000080000000000000000a00002000000,
  0x280000000000000200000000000020000000000000000000000000000000080000002000000,
  0x20000000000000000000000000000000000000000000060000000000000000000000000000000,
  0x600000000000000000000000000000000000000000000000000008000000000000000000000,
  0x3000020000000000000000000000c0200000000000000200000000000000000006000000000,
  0x60000000000010000000000000000000000600000000000000000000000000000000000000000,
  0x80000000000000000000000000000080000000000000000200000000000000000002000000],
#[0x800000000080000000000000000000000000000000000004000000000000000000000,
  0x200000018000000000800000060000000800000000000000800000000000000000000000,
  0x8000080000000000000000200000000000000000006000000000000000000000000000002000000,
  0xa000000000000000000000000004000000020000000000000060000000000000000,
  0x1200000000000001000000000000000000000028000000002800030000001000000000000,
  0xe00000000000000000000000000000000000028000380c00000000000300000000000000,
  0x10000000000000000000000000000010000000000001000000000000001000000000,
  0x10000000000000000140000000000000000000800000000000000000000000000000001000000000,
  0x200004000000000000000000000000400000000000,
  0x20000000000000000000000004000000100000000000000,
  0x60000000800018000000000000000020000000000000000,
  0x38000080000000000000000000006000000000000002008000780200000000000000000000000000,
  0x18000000000000000000000e000000480000000000020000000012000000,
  0x1800000000000000000000000000001000000000000000000008000000000000030060,
  0x18000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000800000000000000000000020000000000000000000000000000000],
#[0x1000000000000000000000000000000c00000010040,
  0x10000000000000000030000000000000040000,
  0x480000000000000000a000000,
  0x2800000140000000000000000000000000010000000000000000000000001800000060,
  0x180000000000000000000000000000000000000000000000000000000000,
  0x600000000000000e0000000000000000000000800000000080002800000020080000000000000,
  0xe00000000000000a000000001600006000000000000000008000180a0000000000000000,
  0x2000000000000000800000000000000000010000000000000000000000000000000000000c000000,
  0x100000000000000000000008000000000000000000000000000000000000000001000000060,
  0xa0000000000008000000000000000000000200000000000000000000000040000001000000000,
  0x501a00000000000200800000000000,
  0x40000000000000000000000000000000080000c0000000008000000,
  0x18000000001800000020000000000008000000000000000000000000000000000000000000020000,
  0x600000000000000000000000008000000000002000000000000002000000,
  0x20000000000000000000000000000000000000000000000000000006000000000000000000020,
  0x200000008000000000000000000000200000000000000c0],
#[0x28000400200000000000000200000000000000000000000000080000022000000001600000008000,
  0x100400000018000000a0000600800000000000a0080000006000000,
  0xa0000000000000040000000000000000000000000000040000000000000000000000000000000,
  0x18000000000000000000000000000000000000e00000000000100000004000000000000000000000,
  0x40000000000000000000000000000000000601000000000001a0,
  0x2000000040000000000000000000000000000000000000000010000,
  0x2010000000000000000000580000000000000300000000000000000400000020000,
  0x800000000000000000000020000002800000000000000000000000000000000000000,
  0x1000000000000000800000000000000000000000000000000000000000000000000000,
  0x580000002000000000000006008000000000000000000000000000000000080000000000000,
  0x500000000000000000005006000160000000800000000,
  0x18000000600000000000000000000000000000e00000000020,
  0x400000000000000400000000000180000000000000000000000010000000000000000000,
  0x0,
  0x10000000000000000000000000000000000000000000000000000401000000000000800000000000,
  0x20000000000000000000300000000000000000800000010000000000000000000000000000000000],
#[0x80000000000000000000000004000000,
  0xc0000000000000000000000000000040000000000010000000000000000000000000000000000,
  0x40000000000006000000000400000000000300000004000000000000000048000,
  0x60000000006000000000001000000000000000000000000000000000000000180001000000000,
  0x58000000200000000020000004800008020000000000000000000000000028020000000000000000,
  0x3000018000000000800000000000000000000060000a000000000000000018000000000000000000,
  0x800000020000000000000000000000000000020000000800000000000000000000000,
  0x18020000000000028020,
  0x8000000000000000000000000000000000001a00000000000000000000000000,
  0x500000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000000000000000000000000000000005000000000003204800000000000800000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000000000000000000000000000000002000000000000000000000,
  0x14000000000000000000000000200006000000000000000000000000e0000000000000000,
  0x18000480000006000000080000000000000080000002018000000000000010000000000000010000,
  0x2000000400600006000000000a000000380000000000000080002800000060180000000000000],
#[0x600000018000000000000008000000003000000020000000000008000000000000000000,
  0x160000a000000000000000000000280000000000000000000000000000000000000000000,
  0x300000000000000000000000000040000000000000000000000006000100000000000000000,
  0xc0000000000000000000000000018000000002800000000,
  0x10000000000000000000000000000000000000000000000000000000004000000,
  0x4000000380001000000000000000000000000000000000000000,
  0x2000000000,
  0x100000000000000100000000000000000800000000000000000002000000000000000008000,
  0x900000000000000000000000000040000000000000020080000000000000000002000000000,
  0x18000000000800000160000000000008000000000000000000000600000000000000000000008000,
  0x18000000000000000000180000000018000000e00000008000000000000000000,
  0x40000000002000000000000000000000100000000000020200000000000060080001800000000,
  0x20000000000000000000000800000000000000000000000000000000000080000000000000000,
  0x10000000000000000000000000000000000000400000000000080000000000000000000000000000,
  0x4000000000000000000000100000000000000000000000000000000000002000000000e000120,
  0x20040000000000000000000000000000000000400000000000],
#[0xa00000000000000000000000000003000000000000000000000000000,
  0x28000000000000000000000000000000000000000000000000000a0,
  0x6018000000c0000001800040000000000000000000000000000000140000a00000000000,
  0x80000000000000000000000010000000c00008000000000000000000000000000000000000,
  0xa03800000000000000000000000000a0000000800000000000000000000000000000800000000,
  0x2800000000000002800000000000000800000000000000000000020000000000000000,
  0x8000000a000000000000000010000000000002000000000000002000000080200000000000,
  0x1000000020000000000000000000000002000000000000000000000,
  0x8000000000000008000000200000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000000000000000500000014000000,
  0x20000000000000000000002000028000000000000000000000000000000000,
  0x4000000000000000000000000800000000000000000000000000000000000008000,
  0x20000000000000000000000000000000000000000000000000000000000000,
  0x600000018000001c00000070000000000000000000000000000000000000000000000020,
  0x600000018000380000006000000000a00000000000000600000038000000000002000000],
#[0x200000000020000000000008000000a0000000000000000000000000000000000002800000000,
  0x400000000000000000000000000000000000000000000001800000000000000000000000,
  0x18000000000000000000000a00000000000000000000000000000400000000000000000006000000,
  0x40000e0000002800000000000000000000000,
  0x400000000000000000000000080000000000000000000000000000000000001000000080,
  0xc000000000000008000000200000000000000000000000000000,
  0x800000000000001000000000200000000000000000000000000000000000000000000,
  0x8000000000000000000000000000000000000c00000020000000600000000000,
  0x400000008000080000000008000000800006010000000000002000000,
  0x20000000000000000000000006000020000000000000000200000000000000000000000000000,
  0x2000020d800008000000001800000000000000000000000,
  0x200010000000000200000000000000000000000000000000000000000000000000000000,
  0x80000006000000000000800000000000000002000000080000000000000000000000000020,
  0x1800000020000000000000000000000000000000000200000040000000000000000000,
  0x2800000000000e000000000600000008000000000000000000080000000000000,
  0x40000001004000000000000000000000000000000000000000001000000000],
#[0x1000000000000000000000000000000000010040000000000000000000001000000000,
  0x1000000000000a010000000000000000000000000000000000001200000000000,
  0x4800000000300000000000040,
  0x1000000000000000000000000000000000000000000000000000000000,
  0x18000080200000008000000000000000000000000000020000000000000000000001800000010000,
  0x180200000000000000000000008000000000006000000180000002000000001e000000,
  0x8020000003000000000000200000000000000000800000000000000000028020000000000000000,
  0x80000000000000000200006000000000000000000000000600000000000080000000000000,
  0x200000040000100c000000000000000000000000000000000000000000000000020,
  0x800000000000100200000000000180000006000000000000002000000000000000010000000e0,
  0x301800000000000000c00000000000000000000000000000000000000000000000000000000,
  0x30000001a0000000000000000000003000000000000000000000000000000000000000,
  0x600000000000000000000000000000000000000000000e0001400000000000000000000000000,
  0x800000000000000400000000000000200000008000000000000000000000000000010000,
  0x8000000100000000000000000000000000000000000000000020000001000000000,
  0x400000000000000000000000000000000000000000000200000000000],
#[0x8000000000000000000000000000000000080200002000000000600000008000280000000008000,
  0x2800000000000000000000060000000000000000000000000000000180002800000020,
  0xc0000000000000000000603000000060000000000000000000c00000030060000000000000000,
  0x30000000000000018000000000000000000100600000000000,
  0x800000000000000180000000000000000000012000060000000000000000000000004000000,
  0x20040000000000000000000000000000000000001000000060000000000000000000000000000000,
  0x100000000000000500000000058000000000008000000000000000000000000400000000000,
  0x4000000000000000000000000000000000000000,
  0x18000000000000040000000000000000060000000000000000000600000000000000003000000000,
  0x80000000000000000000000000000000200000000000000000000008000000000002008000,
  0x60000000000000000000000000000000000001800000000000000000000000,
  0x60000600000000020000000000000000000000800000000000600000020000000000800000000,
  0x1800000000000200800000160000e000000000600000050000000000000000000600000000000000,
  0x18000000c0001200000000020000001800008060000e00000000000000e0,
  0x8000000000000000000000000000000000000000000000000,
  0x200006008000000000000000000100200000000000000000000000000],
#[0xa0000000000000000000000000000000000000002000000,
  0x1000000000000000000000000000000000000000000000000030000000000000000100,
  0xc00004000000000000000000000,
  0x10000000001000000000000002800000000000000000000000000c0000000000000000,
  0x40000000000000000,
  0x100a00000000000000000000000000000000000010000180000000000000,
  0x800000000000000004000000700000000000000000000000000000000002800000000,
  0x38060000a00000000000000000800000000000200000028000000601800000160000000000000000,
  0x38000000600000000000280000000000000000600000000000180000000038000000200000000000,
  0xa000000000000000000000080000000000000000000000000020000000000000180,
  0x800000000000000000068000000000000000080000000000000000000000800000000,
  0x800000000000000800000000000000000000010000000204000000000000a010000,
  0xc000000200003000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000180000000000000000000000000000000,
  0x200000000070000000000000000000000000000000000000000000048000000000012000000,
  0x200000000000000000000000000000c000000],
#[0x40000000000000000000000000000000000600800000080000000000000000000000000008000,
  0x500000000000000000000000008000000000000000000000000004000000000000000000000,
  0x20000000000000000000000002000000000000002000000,
  0x20000000000028000001c03800000000000000000000000000000800018000000000000000000,
  0x200000000000002a0000000800058000000001800000000001c000000180200000000000,
  0x28000000000000000000000a00002000000000c000000,
  0x600000000000000000000000000000000000068000000600000000000000000000000000,
  0x38000000000020000000000000000000000000000000028000000000000000000000000000018000,
  0x40000000000000000000000000000000,
  0xc00000000000001000000000000000000000000000000000000020000000000000000180,
  0x10000000000000000000000380000000000000000000000000000000000004000000,
  0x200000000000000000000000000000000000000004000020180000000000000,
  0x800000000000000800000000,
  0x4000000000000000000000000000000000000,
  0x8000000000000008000001c000000180000000000000000000806000000000000000000000,
  0x40160000000800000000000000000000000001200000068020000200000000000000000000000000],
#[0x8080000000000000000000001800000000000c000000480000000000000580000000000000,
  0x280000000000000000000008000000000000000000000000000000000000,
  0xc0000000000010000000000000000000000000000028000000000000000000,
  0x8000000000000000000080000000000000000000000000000000000008000000,
  0x4000000000000000010000000000000000000000000000000000000700000000000200,
  0x40000000000000000000000000040000000000000000000000000000000040,
  0xa000000000a00000000000000000000000000000000004000000000000004000000,
  0x480000000000000180000000010000000a000000,
  0xa0000004800000000000600000000000000000000000060,
  0x2000000080000800000000000000400000000000000000000000000000c000000000000000000000,
  0x20000000000000260080000800000000000000000000000000000002000060000000000000000,
  0x28000000001800000000000000800018000000000000018000000000800018000000002800000000,
  0x8000000000000000000000200000000000180000002000000000a00000000000000000000000000,
  0x40000000008000020000000000000040000000800000000080000000000000,
  0x2000000000000002008000000000000008000000a00000000000000c0000000000020000,
  0x400000000000000000000000000000200000000000000200000000000000200000000000],
#[0x5000070000000c0000000000000080200000000000000200000000000080000002000000000,
  0x20000000c000000000000000000000000000000068000300000000000000200c0,
  0x80000000000000000000000000000000000c030000001200000000000000000000000000,
  0x2000000000000000000000000c000000000003000000000000000000000000000000002000020,
  0x20000000000000000000000000000000000000002000000000000000000008000,
  0x80000000000000000000000000000000c00000000000000000008000000000000018000000,
  0x2008000000000000000000000000000000000000a000020000000000000000000000006000000,
  0x200000008020000200000000000000000000008020000000000000000001200000000020,
  0x180000000000000000a00000000000000600000000000000000000008000,
  0x60000000006000000000000000000000000000000000000100000000000000000000000000040,
  0x600000000000000600000000100000000000000040000001000010000,
  0x18000000000000000000000000000000000180000000000000100000004000000,
  0x10000000000000000000060,
  0x10000000000000000000000000000000000000000000000000000000000030000,
  0x4000000000000000000000000000000000000400000000000000000000000000000,
  0x200000000000020000000000000000080000000000000000000000000000],
#[0x2800000000000000000000000,
  0x80000000000000000200002008000000000000000000000000000008000180000004000000,
  0x20000000000000000001e0000001800000000080000000000000000000000000000,
  0x38000000600000000000000000000000000000000000038000,
  0xe0000a000000000200000078000000600000000000380000000000000000e00002000000,
  0x180000000000000,
  0x1000000000000000000000000000003000000000000000000000000000a00000000060,
  0x800000000000000000002000000280000000000000000000000018000000000000000000,
  0x100200000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x8000000000400010000000000000000000000000000000000000,
  0x100000000000100000000000000000000001806000000400000000000120,
  0x4000000000000000010000000600000000000000000000000000280c0000000000000000,
  0x1800000000000000000010000000000000000000000c028000000000000000000000400000000000,
  0x800000060000000000000060000000000000000000001000000000000001800000000,
  0x800000000000001800000000000000000000060000002800000160000000000008000],
#[0x300000000000000080000006000000000000000000000000200000000000080200002000000,
  0x2800008000000000000000000000000000000020000000000000000000c0,
  0x600000000000000000000008000000000000000000000000000000000000000800000000,
  0x280800002000000000000000000000080000000000000000000000000000000000000008000,
  0x8000000000000008000000000c000000000002800000000080000000000000000000000000000,
  0x1400000000000000000000000000000000000000000000000000000000000000000020000001e0,
  0x60000000000000000000000c00000000000000000000000000001200012000000000000000000000,
  0x200000000000000000000000000000000000000000000a0000000000000000,
  0x1000000000000000000000000,
  0x18000000000006000000000000000000000000000000000000080000000000000000000000000000,
  0x800000000000000000000000000000008000000000000002000000000000000000000,
  0x28000000005800048000000000800000000000000000000000000000000018000000007000048000,
  0xe000000180000000018000000000002000000080000000000000000000000000000,
  0x9800000000080000000000000080000000000060000000002000000000000006000000,
  0x40000000000010000000c03000000000000a01000000040000000000000000,
  0x300000004000000],
#[0xe00000048000000000000010000000000000000000000e0000000000000000000a0,
  0x101a0000001000000000000000000000040000400000000000,
  0x48000100000000000000480000000000000300000004000000580000000000000000000000000000,
  0x60000000000000000000000000000000300000000000000300000000000000000000000000040,
  0x40000600000018000000000000000000000200000000000000000000000040,
  0x400000000000000000000000000,
  0x40000001000000000180000000000000000000000000000,
  0x20000e01800008000000000000000000000000000000000000000000008000,
  0x500000000018000000200000018000080000000000000180000000000000480000000000000,
  0x600000000000000000000800000000000003806000000000003800000000,
  0x8040000000000020000000000000000000000200000000000000e00000008000000000800000020,
  0x80000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80001800000000080000000000000380000000000000000000000000000000000004000000,
  0x400000000000000600000000000000000000000000000000000008000,
  0x30000000000000000000200000000000000002400000000000000400000000000,
  0x4000000000000000000000000000000000000000000000000000000005800000080],
#[0x18000000600000000000000000000000000000a00000000000000000000000100000000000000080,
  0xc000000000000000000000000600000000000180000000040000000000000000000,
  0x180c0000000000000000000000000000060000c0000000000000000000000000000000,
  0x600000000000001000000000000000c0000001800030060000000000000000000000000000000,
  0xa00000068000000200000000000000002800000000001c00800018000000e000000,
  0x200000000060000000000000000000000000000000000000000008000000000000000000000a0,
  0x8000000000006008000000a0000000000000000000000000000060000003800000000,
  0x400000000000080000000000000000000000000000000000008010000,
  0x60000000000000000000000000000000000000000000000000000800000000,
  0x80000200000000000000000800000000000000000000000000000000000000000000000000000,
  0x200000000000000000000014000000000000000000000000000000000000780400000018000,
  0x700000008000000000000000000000,
  0x800000000160,
  0x80a00000000000000000000000000000000000000000000800006000000000000000000000,
  0x80000002000060000001000000000180000000000000000000800000000,
  0x100000000000000080000000000040000000a00000008000000200000000000000001000000000],
#[0x180000000000000000000000008000080400000000000000000000000000000000000000000,
  0x2000000000000006000000080000000000060180000000000060000000000000000,
  0x200000000000001200000000000000000000028000000000800000000000000000000000,
  0x10000000000000010000080200000000000000200000000000000a0000c000000480000010008000,
  0x2800000000000000000000000000000006000000000000000000000,
  0x1000000000000400000000000000000000000000000001800000000000000000000000,
  0x12018000180000000000000100000000000000100000000000000,
  0x400001000000000000000004000000000001004000000000000000000000000000000000000,
  0x100000000000000000000000000000080000000000000000000000000000040000000000050000,
  0x200000000000000,
  0xe0000000804000000000000000000000,
  0x10000000400000000000080000000010000000000002000000080200004000000000c0,
  0x1400002000000080000000000000000400000010000000000000000000,
  0x800018000000200000000000000000800000000001c0000000002000000,
  0x58000000200000000020000008000000000000000000000000000200800000000000000000000000,
  0x180000000000000000600000000000080000000000000080000006000000000200000000000],
#[0x400000000000000000002802000000000000016000000000000000000000080000002000000,
  0x600000000000000001800000000000c00000000000000000000000000,
  0x16000000000000002000000000000000000000180000000008000000000000000000,
  0x60000000000000000000000000000020000000000000000080000000000000000000800000000,
  0x1000000000000000000000000000000000020000000001000000000000000000000000,
  0x0,
  0x580000008000000,
  0xa0,
  0x100000000000000000000000000000,
  0x4000060400000000000040000002800000000,
  0x38000000000000000000000001800000000000000000000000000000000000000000000000000000,
  0x80000016000000000000000000000000000000000000000200002000000,
  0x2000000000200012008000080a000060,
  0x200000000000000000000000000280000000000000000c0000000000000000,
  0x80c00000000000100000000008000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000002000000000000000002000020],
#[0x10000000000000000000000200000000000,
  0x50000000000000000000000000000000000001400000000000500000000000000000000000000000,
  0x500000014000000000000020000000000005800000000000000000000000,
  0xc03800048000000000000000000000000000000000000000000000000,
  0x0,
  0x1818000000000001000000000000000002000000,
  0x20000a00000000000000000000000000000000000000000,
  0x18000000a00002008000000000000020000000000000000000000400000000000100000000000000,
  0x180000000038000000000000000000080000000000000001c000000,
  0x20000000800038000000a00000000020000000000008060001200000000000,
  0x600000000000000000000018000000000012028000000000000040000700000000000000,
  0x6000000000400000000000000a000040100000000000000000000000000000000000006000000,
  0x10000000000000000000000001800000000000400000000000,
  0x1000000000000a000000000400000000000000000012000000000000000040000000000000028000,
  0x300000000000000000001000000000100002000000000000000000000000180000000000000,
  0x40000000000000000000000000000000000000000000000000000000030000000000000000000],
#[0x10000000000000000000000000004000000,
  0x80200000000000000000000000000000000000000000000000000020000000100002000000080,
  0x8000000000000000020000000000000000000000000000000000000000000020000002000000000,
  0x300000000000000002600000000000000a00000000000000000000000000280000000000000,
  0x140000000000000000000002010000020000000000000000000000810000000,
  0x38000000200000018000000000000000020000000000018000000000000000200000000000000020,
  0x8000000200000060000000000016000000000000000000000000000000000000000000000000000,
  0x200006000000000000012000000000e000000000003800000000000000000000000,
  0x8000000000000000000000200000000000000000000000000000400000000000000000000000020,
  0x80000000000000000000000000000000200000000000,
  0x1000000000000000002000000000000000000000000000000000000300000000000020,
  0x20040000000000000000000000000000000000000000000000000001000000000000001000020000,
  0x1400000010000000000004000000000000000000000000400000020000,
  0x80000004000000000000000000000000000000000000000000000000000000000000000000000,
  0x80000000000040000000000000000000000002000000000,
  0x1c00000000000000000000000000000000000000000700000000000000],
#[0x1c0000000006000000000000000000000000000000000000600001800000000580000000000000,
  0x1800000000000000000010000000000000000000001800000000000,
  0x18000000000002000000000000000000000000000006000000000200000000000100000000000000,
  0x1800000000000000000000020180000002000000000000000000000000000800000020,
  0x80000000000000000000006000000000000000000000000000000000000280600000000000000a0,
  0x200000000000180000000008000000000000000000000000000000000080000000000000,
  0x800000000000000000000000000000000000020000000000000000,
  0xa0000000000000000000800000000000000000000000000000600000000000000000000000000,
  0x1600000008000280000000000000000000000010000000000000000000000800000000000,
  0x500000000000000600000000000000000000000000000,
  0x20000000000000000000000002000020000000000000000000000005000020000,
  0x300800000000000000e00000040000000000000000000000000000000000,
  0x4000000000000002000000000000000000000000000000000000000000008000000,
  0x400000000000000001000000000,
  0x2000000000000000000000000200004000000000000000000000,
  0x24000000080000000000000000000000000000000002000000000500000000000020],
#[0x600000000000000e01800008000000e00000000020000000800028000000003800000000,
  0x2a000000000000000098000000000000000000000600000000000000000000000000,
  0x20000000800000000080000000000120000000000000000000001800000000000000002000000,
  0x2800000000000000000000000000000000000000000600000000060000001800000020,
  0x600000000000580000000000000000000000030000000000000000000000000000040000,
  0x300000000000000000000012000000000001800000000,
  0x1000000000000000000000000000000001800000000000600000028000,
  0x300000000010000000000000000000000000004000000300000000000000,
  0x3008000000000000000000000000000000000000000001000000000,
  0x8040000800000000000000000000000000000400000000000000001000000000000000000000000,
  0x8000000000000000000000000000000000100000000000000000000000000000000000000000000,
  0x60000000000000000080000000000000000000000000000080000000000000,
  0x20000000000000000000000000010000000001000000000000000000000000000200000000000,
  0x200002000000001a00000008000000000000000000080000000008000,
  0x20000000000000000000000006000000180000002000000000000000000000,
  0xe04000000000000200000000000000000000038000000000000008000000600000000000],
#[0x8000000000000000000200000002000000000000000000000000000000008000,
  0x800000000200000000000000000000000000000000000000000000000000004000000,
  0x800800000000000000000000000000000000000040000000000008000000000000000000,
  0x2600000000000000200000000000000000000000000,
  0x1c000000000000000000000000000000000040000000000000200000000000000000,
  0x100000000000070000000001000000000000000000010000000000000000040,
  0x30000000000000000000000000000000000000000000040000580000000000000,
  0x3000000000100000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000001201000000000,
  0x40000000000050000000000000000000000a010000000000000000000000000000000000,
  0xc000000000c000000000000000000000000003000000000100000000000000,
  0x20000000080000000000000181c0000000000018020000000000018000000000000000000,
  0x600000008000000000000000000000000000000000000000000000000280000000000000,
  0x1800000000000600000028000000000000018060000000000000000000a0000000000000000,
  0x200000000000000600000000000000200000000000000002000000020000600800000000,
  0x8000000000000000000000400004000000000800000000000000000000000000],
#[0x80000000000000100000000000000000000000000060000000002000000000000002000000,
  0x8000000000000000000000800000000060000000000000000000000000000000000000000000000,
  0x700000014020000000000000000000000000000000000000000000000000000000000000000,
  0x1602000000000000000000000000001c0200000000000000000000000000000,
  0x300000000020000000000000000000000c0000000000000000000000000020000,
  0x80000000000000000000000000000000000000020000000000000000000001000020000000,
  0x60000000000000000000000000000000000000000000000000000000000000180000000000100,
  0x8000000000000000000000000000000000000800000008000000000000000000000000000008000,
  0x40000000000000000000080000000000000001000000000000000000002000000000000000018000,
  0x2058000700000000000000000000000000000000e000000000000800000020080000000000000,
  0x20000000000038000000000000008000000000800000000000000800008000000200000000000,
  0x28000000000000000000000000000000000080000000000000000200000008000000000000000000,
  0x4000000000000000040000080c0000000000030000001e0,
  0x18000000601000000000,
  0xc0000001800000000000600000000000000000000000000000c028000,
  0x680000000000000000001804000000180001800000000],
#[0x400000000000000002000000000000000000000000000000000000000,
  0x50000000000000000000000000000000000000400000000000000000000000000,
  0x200003000000000000000000000000000000008000100000000000000000000001000000000,
  0x2000010000000000000000000,
  0x2000000000000000000000000200000000000,
  0x2800000000080000800000000000004800000000000000008000000000000000000040,
  0x10000000002000000000000000000000000000000000000000,
  0x180000000000000180000000000000000000000018000180000000000000000000000068000,
  0x6000000000000000000000380000000000000000006000000000000000000000000,
  0x100000000000000060000e00000048000000000000000020,
  0x600000018000000000002000000000600000000000300000006000000000000012000000,
  0x40000001800000000000000002000000000000000000100000000000000000,
  0x100000800000000000000000000010020000000000000000000001800000000,
  0x48000000000000000000000000000010000200000000000000000000000000000000000000000000,
  0x80100000000000000000000000000080000000000000000000000000000000000000000000000,
  0x40000000000000000000000000000000000000000000000000000000000000000000000000000040],
#[0x20000000000004000000000000008000000000000000030000,
  0x280000000000000000000000000000,
  0x1000000000000000000000000000000000000000001001000000040000000000000180,
  0x600000000000100000000010000100000000040000000000000000000000000000000000,
  0x1000000000000000000000000000000000000040100000000000000000000000000000,
  0x20000a00000000000000007000000000000001800000000000001800000000000000000000000,
  0x800000000000200000008000000000000000000000a000000180000000018000000200000000000,
  0x800000000280000800000120000000000000000080000000000000,
  0x8000000000000000000000200000000000000000000000000000000006008000000a0,
  0x88000000000000008000000000002000000000000000008000002a00000000000400000000000000,
  0x2000000000000000000000000002002000000000002000000000000000000000000,
  0x800000000000000000000000000000000000000000000200000058000,
  0x14000000000000000000000300000000000000000e00002008000,
  0x140000000000000080000003000000000000000000000000,
  0x140000000000000000000005000000000,
  0x800000000000000000000000000600000000000000800000000000000c000000000000000038000],
#[0x80000004000040000000000000000000000000000000,
  0x20000000000010020,
  0x10000180000000008000000000004000000001400000000000,
  0x6000020000000000000000000000002000000000000000000000,
  0x280200000000000000a0000000000000060000000800000000000a00000000000000200000000000,
  0x18000080000000008000180000002000000001600000000000,
  0x2800000000000000000000000000000000008000000004800078000000000000000000000a0,
  0xa0000000000000000000000000010000000000000000040000000000000000000000000000000,
  0x280000000000000000a00000000000000400000000000000000000000000,
  0x180000000000000000000000000000000000000000000000000000000000000001000000000,
  0x3000000000000000000000000000000000000000000008800000000000000000000000,
  0xc000000000400000000000000000000000000000000000000000000000000000000,
  0x100004000000000000000000000000000000000000000000000000000000580001000000000,
  0x400000000040000005800000000000e00000000000000000000000000,
  0x20000000000004000000000000002000000000000000000000000000000000000,
  0x60000000000000000],
#[0x8000000000000000000000000000000000000201000000000000000000000000,
  0x20000000000000000000000000000000000000180000000000000,
  0x20000000000000000000004800000000180001800000120000000000000000000000002000020,
  0x180000000000000000000000000000380000000000000000000000000000000e0000000000000020,
  0x300e00000000000000000000000000080000000000000000000000048000,
  0x600000008000000200000000020000000000000020000000800000000000000000000000000e0,
  0x40000400000000000000003000000000,
  0x8000000000000000000000000000000000000000000000000200000000000000000000000038000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000,
  0x30000000400000000000000000000000100000400000000040000000000000000000001000000000,
  0x10000000000000000000000000000058000000000000000000000000000000000000c00000010000,
  0x300000000000120000000000000000300000000000000000000000000000000003000000000,
  0x1800000000000000000000000000000000000000000000000000000,
  0xa000000000000000000000000000000000000000600000000000000000000018000,
  0x60000000000000060000000000000000300000000000000000000000000000,
  0xc0000000000000000000000000000000000000000000000000000000000000000600000000000],
#[0x280000000008000080000000080000000000000000000000200000010000000000006000000,
  0x2000000080000800000120000000000000000580000000000000,
  0x60000000800000020000000000000000000200800000060000a000000080e0,
  0x200002000000000000000008000180200006000000000000000000000000000006000000,
  0x2008000000000000000000000080000800000000000000800000000000000000000000,
  0x8020000001800000020000000000000000000000000000000,
  0x100000002000000200000000000000,
  0x200000000000000500000000000000000000000000000000000000000000000001800000040,
  0xc0000000000000000000000000000000000000000020000000000000000000,
  0x200000000000000000000000000000001600014000000000800000000000000000000020000,
  0x80000000000000000200000000000000000000000000000000000000000000000002000000000,
  0x400000000000000200000000000000000000000000000000000020000,
  0x28000000000000000000000000000000000000000000000000000400008000000080200000000000,
  0x600000000000000000002000000000000000000000000000000000000020000000002000000,
  0x20000000000000020000000000000000000800000000000000000000000000000000000040000,
  0x80000000000000000000000000000000000000008000000000002000000580000000000000],
#[0x700000000008000380a000020180000000000000000000002000000000000000000000,
  0x80000000000000180000000000000000000002000000001c0000000000000000,
  0x400000000000000400000000000000000010008000000000000000000,
  0x100000004000000000000000000000000000000000000100000000000060000000000000000,
  0x400000018000000000000000040000000000000000000000000000000000000000000000,
  0x2800028040000000000000000000000000010000000c000000000000000010000,
  0x0,
  0x50000000002000000080000000000000000000000000000000000001000000000000000000000000,
  0x10000000000000000000000000400000060000200c00000000000,
  0x40000000000000100000000000000000000000000000000000000008000000000000000000000,
  0x10000000000000000000000000800000000000000000000060000000000000000,
  0x8000000000000008008000000000000000000000000000000000000200000008000,
  0x700000000000000100000006000000000000000000000,
  0x8000000000800000000000000000000000000800000000000000000000008000,
  0x600000000000080200000000000000000000000000000000006008000000000002000000,
  0x800000000000000800000000000000000000000000000000000120b80007000000000],
#[0x18000000600000000020000000000008000000000000000000000000000000020000000000000000,
  0x2000000080000000000000000200000000000000000008000000000200000000000,
  0x140000002006000000000000000000000000001802000000000001800000000000000000000000,
  0x200000000000000000000000000000000000000000000c02000008000000002800000000,
  0x1200002000000000000000000000680000000000000000600000000000000000000000000,
  0x40000000000000000000000000000000000007800000000100007000000000000000000000000,
  0x2000000000001000000000000000000000000000001c07000000000,
  0x100000004000000000000004010000000000000000000000000000060000100000000000000,
  0x60000000000000000000000000000000000000000000000000000000000000100000000000000,
  0x120000000000000000000400000000000000000000000060000000000028000000000000000000,
  0x400006000000180000000000000000000000000000,
  0x40000000000000000000002800000000000005000000000000c0000000000000000,
  0x20000005800028000000001800000000000001000000000000000000000000001000000000000,
  0x8000000000002028000000000000018000000600000000000700000000000000,
  0x38060000000000018000000000800000000000a0000000000000000000001802000000,
  0x28020000000000000000000000000000000001200000000000000003800038000],
#[0x6000000000400000008000000000000000000200000000000000000000002008000,
  0x20000000000000000000000000000000000000000000000000000000000000,
  0x802000000000000000000000000000004000000000000000000008000000000000000000,
  0x200000018000000000000000000200000000000000080200000000000000000000000000,
  0x180000000000000280000000000000000000000000000000000000000000000000c0,
  0x50000000003000000140001800000000000000000000000000000000000030000000000000050000,
  0x380000000000000001200000000000000000000000000000000000000000001400000000000,
  0x800000000100000000000080000000000000000000000000000000500000000000000,
  0x401000000000000000000000180000000000000000000000000020000,
  0x1c00002000000000000000000000000000000010000180000000000000000000000008000,
  0x180000000000000000000000000000000000002000000000000000000000000001800000000,
  0x81200000000000c80000000000000000000000000000000000000010000000400006000000000a0,
  0x8060000000000000000001202800018000000000000000000000a000000000000000000000,
  0x2000000481800000000000000200000008000180000000028000000a0000a0000000000000000,
  0x800000000000000000000000000000000008000,
  0xa00000000000000000004000000000200006000000],
#[0x2800000000000c00000028000000000000000000000a0100000000000000600000000000040,
  0x40001000000000000000000000000000002201000000000000a03000000000,
  0xa000000380000004000000000000000000000000000000000000000000000000000,
  0x3008000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000040000400000000000000000000000000000001000000000,
  0x8000000000c0000000000000000000000000010000000000000000000001e000000,
  0xa0000000000000000000003000000000100000008000000,
  0x0,
  0x20000000000000000000200000000080000c008000000000006000000000000000000000,
  0x6000000000000000000000000000000000000080000000000000000000000000000,
  0x20000000800000000000607800000000000000000000000000600000000020000000000020020,
  0x18000080000002000000180000000000000001a00000000000080000002000000,
  0x1e00000000000000005000000000000000000058000000006800000000000e0000000002000000,
  0x28000000000000000000000000800040000000200000000000000e01800000000000604800000000,
  0x2000000000200000000000,
  0x80000000000000000000000000000000001000000000000000000000060000000000000000],
#[0x20000000800000000000000000000000000000000000020000000000028000000000800000060,
  0x2000000000000000000000000000000000000000000002008000000000000000000,
  0x800000000000000004000000080000c0000000000000000000000000000000000000000000000,
  0xc00000000000000000000040000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000040000580000000000000,
  0x100000000000000000000000000000000000000000000000000008000000300000000000000,
  0x18000,
  0x180000000000000000000000000000,
  0x4000000000000000000000,
  0x2400000000000000000000000000000000000000000000000000000000000c0000000000040000,
  0x280600000028000001c00000000000000000000000000000000000000000000600006000000,
  0x20000000000008000000a000000280000000000000000000000068000580a000000,
  0x18000000a00000000020000000000000000000000000000000000000000000000000e028000000a0,
  0x80a00000020000000000000000000000000000000000,
  0x1800000060000002800000000000000000000000000000000000000000000000000000,
  0x1a00000000000000000800000000000000000000000000000000000000],
#[0x8000000000000000018000000000000000000000000000000000,
  0xc000000000000002000000000000000000000000000000000000,
  0x68000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000020000000000008000000200000000000000000000000000000,
  0x380000000000000000000000000000000000000000000000004800000000,
  0x200000000000000000800000000000000000010000000600000000000000000000000000,
  0x300000000000000000000000000000000000000000000000200000000000080000000000000,
  0x3002000020000000000000060100000000000020000000000000000000000002000000,
  0x200000000020000000000000000000600000000000,
  0x80000000038000000000000008000280000000000000000000000000000000200000000000,
  0x18000000001800000000000000000000000000000000000000000a0,
  0x20000000000000000000200800000000001600000000000000200000000020,
  0x80000000018000000000000008000000000000000000000000000000000,
  0xc0000001800000000400000000000000000000000000000000000006000000,
  0x600000000000000005800030000000c03000000000000000000000000,
  0xc000000000600000018000000000000000000000000000018000],
#[0x2800000000000000000018160000001800000000000000000000000000c0,
  0x402000000000000001000040000000000000000000000000000000000000000000010000,
  0x400000000000000000000000000000000000080000000000000000000,
  0x1000000080000000000000000200000000000000000002000000000000000000000000,
  0x2000000000000000000000000000400000030000000400000000000000000000000000,
  0xa000000000000000000000000000000000000000800000000000000000000000000,
  0x800000000000000000000020000000000000000000000000000020000000000000000,
  0x40000000000000000000000000008000000000000000000000000000000000000000000000000,
  0x80000000008000000000000008000000000000050000000000000000000000000000000000,
  0x18000000000000000020000200000048000000000800000000000000000000000001e0,
  0x50140001200000048060000000000008000000000000000000000000800000000000000000000060,
  0x8000001200000000000181000000000000000000000018000000000000000000000000000000000,
  0x6000000000000000018000000c000000,
  0x10000080000000000000080000000000000080200000000000000000000000000000a0,
  0x180000000000000000000000000000000000000010000000000000000000,
  0x200000000000000000000000000000000000000000000000000000000000000000000000020],
#[0x5000000000001200000000000000000800000000000800000000000,
  0x40000000000004000000000000000000000300000000000000000000000000000000000000000000,
  0x10000000c000000000000000000000000000000000000700000000000000,
  0x6000010000000000000000000000000000010000,
  0x6000000000000000000000000600000000000000000000000000000000000000000,
  0x4000000000001800000000,
  0xa0000000000000000000000000000000000000000000000000000000000000,
  0x30000000000000030000001000000000000,
  0x2806000000000000000000000000000000000000000000000000040180000000000000,
  0x8000000600000000000000000000038000000200000008000000004800000000000000000000000,
  0xa00000000000000000000048000180000000000000000600000000000,
  0x2800000000000002802000000000000000000000280000000000000,
  0x8000000200000000000,
  0x10000000000008000000080000000000000000000002008000000000000008000,
  0x1800000000000400000000000000000000000040000000000000000000000000000000000a0,
  0x60000001000008000000000000000000000000000018000000000000000000],
#[0x18000000000000000000000001800000000000000000000000000080000002000000,
  0x20000d000000080600000000000080000000000000000000000000000000000000000000000,
  0x48000200000000000000000000000000000000000000000000001a00000000000001a0,
  0x30000000000000000000000000000020000000000000000000500000000000000480000000000000,
  0x2000000000000002000000000000000000000,
  0x18000001c0000000000000000000000800000000000000000000000000000000000020,
  0x2000000080000002000000000000000000000000000000000000,
  0x80000000000000000000000002000000000000000000000000000000000000000000000000000,
  0x280000000000000000000000000000000a00006000000000000000008000000a0000000800000000,
  0x80000000000000000e0000000000000000000002800000000000a000000000000000008000,
  0xe0280000000000000000004800000000000000006000020280000000000000000000000000000,
  0xa00000008000000001800000020000000000000000000000000000000,
  0x18000180000000000000000000000000000,
  0x40000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1800000160000000000000000000000000000000000000000000000000000000000000,
  0x10000000000006000000100000000000000000000000000000000000000000000],
#[0x4000000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000c0000000000010000000000000000000,
  0x8000000000000000000000000000000020000000000000000000000000000000000,
  0x20000000000000000000000000000000000000c0000000008000000,
  0x20000000000008020000000000000000,
  0x80000000000000080000000010000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000a0100000000000000000000002000000,
  0x20000000000000000040000000000000000000000000000000000400000000000,
  0x8000000000800000000000e000000000000000000000000e00002068000,
  0x1800000060000000000000180000003800008000000001800000000001a0180000000000020,
  0x20000000000018000000000000000000000000800018000000200800068000000000000000000,
  0x8018000000000006000000000000000000000400000000000000000000000000000,
  0x280002000000000000000002000000000000000000000000001000000000,
  0x280000000000000000a0000000000000000000000000068000000000000000080001200000000000,
  0x2010000000000002000000000000000028000000000000000000,
  0xa0080000000000000000000000000000000000000000000000000000000000],
#[0x801000000000000000000000000001000000010000000000000000000,
  0x400000010000100000000000000001000000000000000000004000000000000000000000,
  0x4000080000002000000040000000000000000200000000000000000000000000000,
  0x40000000000000040000000000000000000000000000000000000000000000000000000000040,
  0x180000000010000600000000010000180000000000000000000004000000000000000000000,
  0x1800000000000000000000040000000000000000000000000000000,
  0x28240000000000000000000000000000040000001000000000000000000000000000602800000000,
  0x10000000800006000000001000000000000000000000000000000000000000000000000000000000,
  0x20380000800000000000000006000000280000000000000380000800000000000000000000000,
  0x600002000000000e0000000000000000000000000000020000000000000000000000000000000,
  0x38000000000000000000001200000000000000000000000000000000000008000000000000008000,
  0x60000000006000000000000000000000000000800000000000000000000000000000000000000,
  0x800000000000200000000000000000000000000000000000000000,
  0x1400000000000180000000000000000000000000000000200002000000,
  0x400000000000000000000000000000080000000000020000000002000000000000000000000,
  0x200000000000000000000000020000000000020000000000000000000000000000000000],
#[0xc00000000000000000000000000200000000000000,
  0x3000000000000000000000000,
  0x20180000000000000000001400000000000000000000000000000000000000000000000000000000,
  0xc00000000000001000000020000000000000000000000000000000000000000000000000,
  0x80000000000000080000000000000000000000000000000000000000000,
  0x8000000000000010000000000000008000000000000000000000000000000000000400000000000,
  0x200000000000000000000010000000000000000000,
  0x8000060000000000000000080000000000000000000000000020000000000000000,
  0x200000000060000000000000000000000800000000000000000000000000000000000000,
  0x16018000000600000000000000a00000000000001c0000600000000000000a018000,
  0x20000000000000000180000000000000000001800000000000004806000020180000000000000,
  0x1800000000000000000000020000000000000000000200800000000,
  0x9800000000000000000000000000a000000000000000000000000600000000000100000000000000,
  0xa0000001000000000000000000000000100000000000000000000000000000000005800000000,
  0x3000000000000001000000000000400000000000000000000000000000000000000000,
  0x900000000000000180000000010000000000000018000000000000000000000000000030000],
#[0x300000000000000000000000000000000000004000000000000006000000,
  0x100000000000010000000000000000000000000000000000000000000000000000000000000000,
  0x1800000010000000000000000000000c00000000000400000000000000,
  0xc0000001000000100,
  0x40000000000028000000000000000000000000000000000000000000000000000000000010000,
  0x8000000600000000000000000000020000000000006010000000000000000000000000000000000,
  0x1800000000000000000000000000000000000080000000800000000000000000000000,
  0x800000000000000000000000000000000028000000200000000000000000000000000,
  0x68000000200000000000000000000000000000000000020000000000000000000,
  0x18000001a000060080000000000000000000000000000000000000000000080000000000020,
  0x203800000000000000000000060000000000000000000000000038000000000000018000,
  0x18000000000000000000000000006000000000000000000000400000000000000000000000000000,
  0x200000000000040000000000000000000000800000000000000000000000,
  0x20000000000000000000000000000000000400000008000000400000000000000000000000000,
  0x10000000001000000000000e000000000000000010000000200000000000080200000000000,
  0x80000000000000000000000000000000000000000000000],
#[0xc00000000000100000000000000000000000010000000e0000000000000000000000000000000,
  0x400000000000000000000010000000000000020000000000000000000000000000000000,
  0x20000000000000000040000001000030000000000000000000000400000000000000c0,
  0x10000000000000000000000000000000000000000000000000000400000000000000000000000000,
  0x30000000000024000000000000000048000000c00000010000000000004010000000000000000000,
  0x480000000000000000005800000000000000000000000,
  0x30000000000000048000000003000000000000000000000000,
  0x2800000000000a00000000000000000000000000000000000000000000c000000400000018000000,
  0x3000000000700000000000000000004000000000,
  0x80000000028000001a0000000000000020000000000000000000000800000020000200800000000,
  0x18000080600000000000,
  0x80000000000000000000000000000000000002000020000000000000000000000012000060,
  0x2000008000000000000000000000000000008020000000000000020000000800018000,
  0x380800006008000000000004000000000000000008000000000000000000000000000000000,
  0x4000000000000000000000080000000000000000000000000000000000000000000,
  0x800000000000000000000000000000000000000000000000000000000000000000000],
#[0x200000000000000000000000000000200000000000000000000000000,
  0x240000000000000080,
  0x800000000000000c0000000000000000000000000000000000002000000000000002000070080,
  0x8000000000000000000000301400000000000000000000000000000000018020000,
  0xa000000000002000000000000000000000000000000000000000000000000000000,
  0x20020000000000008000000000000000000000000000000000000000000000000,
  0xe00000000000000000000000000200000000000000000000000018000,
  0x120000000000000000000001800000020000000800000000000001000000000000000000000000,
  0x200000000000000000000000020000800000000000000000000000020000000000000000,
  0x800000000000000000000000000a000000001a00006000000000200000000000000000000000000,
  0x180000006000000000a0000a00000000000000a000000000e000000000000000000000,
  0x200000000000000a02800000020000000000000000000000000018000000000000000000,
  0x80600000008000000000000018000000000002000000400000000000000000000000000000,
  0x60180000006000000000000000000000,
  0x40000003000000000000002800000000000000000000000000000000000000001800000000000,
  0x400000000000000180000000030000000000000000000000000000000000],
#[0x6000000000000000000000000000000000000000000000000000100005800000000,
  0x0,
  0x10000000000000000000000000000000000000400000000000,
  0x16000000000005000000000000001000000000000000000000000000000000000040,
  0x400000000000000800000048040000000000000000000000000000000000000000000000,
  0x10000000000000000000080000000000000380000000000000000000000000000000000000038000,
  0x20000000004000000000000002000000000001000000000000000000000000,
  0x10000000000000000040000000000000000000000000000040000000000038000000000000000000,
  0x4000000000000000000000000000000000000000000000010000,
  0x20000000800000000000000000000000000000002000020000000002000000000000006000020,
  0x70000000600000008000000201800000020000201800000000001a00000000000000000000000000,
  0x18000001a008000000000000008000000000006038000000000000000000000000000008000,
  0x800050000001c05000000000000000000000060000000000008000001a000000000e000000,
  0x18060000000000000020000000000030000000000000000000000000000008000000000000000000,
  0x200008000000000000000000000000000006000000000000000000000,
  0x2800000000080000000000000000004000000000000000000000000000000000000000],
#[0xc0000000000000000000000000000000000200800058000000002800000020000000000000000,
  0x18000000000000000000000e00000000000000e00000000000000000000000000000000000000000,
  0x300000008000000000000004000000000000010000000000000000000000000000000000000,
  0xc0000000000000000001800000000080000000000010000000000000000000000c00000000000,
  0x10000001600000000000400000000000000500000000050000000000000000000000000000000000,
  0x200000000000000000002000000000000007800000000000000000000000,
  0xc000000180000000000000100000000000000000a0000400000000000,
  0x600000000000001000000000000000000000000000000000000000000,
  0x48000000000000000000000000004000000000c000000000001000000000000000000000000,
  0x1400000030000000000000000000000001800000000000000000028000000000000000000,
  0x18000080000000000000180000000000000000400000000000000400000000000000000000000000,
  0x180000000000060000000000000000000000000000000000000000000000,
  0x1800000060000200000000000000200000000000000a028000000a0000000000000000,
  0x80000000018000180000000000000000200000000000000000000000000,
  0x80000006000080000000000000000000000000000000000000000000020,
  0x20000000000000080000000000000000001602000000000000400000000000000000800000000],
#[0x10000200000000000000000000000000000100000002000000000000000010000000000000000000,
  0x20000000000000000000000008000000000000000000000000000000000000,
  0xe0000000000038000000000000058020000000000000000000000000000000000000000000000,
  0xc0000c000000000000000000000000000000098000000000000030000000000000000000,
  0xc0000c00000000000001e0000000000000000000000000000000000000000000000,
  0x30000000000000000000500000000000000000000000000000581a0000000000000000,
  0x1200000000000001000000000000000000000000000000000000000000,
  0x0,
  0x20000000000000000000001000000000000000000018000000000000000000000000000000000,
  0x28000080000000000000000000006000000000000000000000100000000000000,
  0x20000000804000000000001800000000,
  0x8000000000000078000000200000000000000000000000080000000000000040000400000000000,
  0x60000000800000020000000000000000000000000000000000000000018000000e000000,
  0xe00000000180000000800000000000004800000000000e000000000e000000480000000000000,
  0x180000000018000000200000000000000000000000000000a0000600800000000,
  0x30000000000000000000000400000000000180000002000000000000006018000001200000000000],
#[0x180000000000000000000000000000,
  0x401000000000000000000000000000001000010000000000000000000000000000000000,
  0x10000000000000000000000000000010000000400000000000100000000030000,
  0x4000000000001000000000000001800000000000000000000000,
  0x30000000000000000000000003000000040000800000000000000000000000000000000000000000,
  0x4010000000400000000000000000000000000100000000000000000000000010000,
  0x40200000000000000000000000000000000002000000000000000000000000,
  0x2000000000000001000000000003400000000120000000000000000000000000000000,
  0x600002000000400000000000000000000000000000000000002000000000000000000000,
  0x2000020000000000000000000000000000000000001800000160000000000000000,
  0x3000000000000000000000000000000000008020001000000000000,
  0x200000000000000000000000000000000000000000000c0000c000000000000000000000,
  0x7800000000000000000000000480001000000000000000000000000080000000000000,
  0x700000000000000480200000000000000200000000000080000000000000000600000008000000e0,
  0x4800000000000000000000000000000000000000000e000000000000000000000000000000000000,
  0x38000000000000000000080600000000000181a000020000000800000000080000000000000],
#[0x400000000000000000000008000000003000000000000200800000000,
  0x6000000000200004000000000000000008000000000000000000380000000000000,
  0x20000000002000020000000000000000000000000000000000000002000000000000000000000,
  0x0,
  0x400000000000000200000000000000000026010000,
  0x0,
  0x800000000000000000000000000000802000000040000000000000080000000000000000,
  0x20000000000000000000000000000000000200000000000000,
  0x1000000000000000000000000000000000000000000000000000000,
  0x60000000000000000000000000040000000000000000060000001000000000001000000000000,
  0x600000000000000000000000000000000000030000180400000000000,
  0x280000000000000000000000000000,
  0x30000000600000028000000000000000040000000000000000001800000000000000001800000180,
  0x200000000000000600000000000200000000010000000000000000000000000000000000,
  0x16028000180000000000000001a000000280000800000000000000000000000080000002000000,
  0x60000002800000000000000000000000000001800000000000006800000000000a00000000000],
#[0x200000000000000200000000000000000000000000001400002000000580000006000000,
  0x180000000000000000c0000000000000000000a0000000000000000,
  0x8000000000000000000000000000000040000000000000000000000000000000000000000000000,
  0x18000000000000000000000000000000000000000002000000000400000008000000000000000000,
  0x180000000000000080000000000000000000000000000000000000000000000000000000000,
  0x10040000000000000000000000000000000000600000018000000000000000000000000800018000,
  0x18000000200000000000000000000000000000000000000000000000000000008000,
  0x200000000000000000000000000000600000000000000000008000000000000000000000000,
  0x180,
  0x40000000000000000000200000000000000000000000048000000000000000000,
  0x80000000000000000000000000000000000008000000000000000000000380e000000,
  0x100a0001000000000000000000000008000000000000000000000000000000000000002000000020,
  0xc0000400000002000000000000000000000080000000000000000000000000000000000000000000,
  0x80000000000000000000004000000000000000000000080000000000000000000000000000,
  0x160000000000000000000000000000000000000000000000000000000000000000004000000000,
  0x600002000000080000000000000000200002000000000000000000000],
#[0x800000000000600000058060000000000008000000000000000000001c0,
  0x800000020000001800000000000000000000000000000800000000000603800000000,
  0x8000000000000000000000000000000000401200000000000000a00000040000000000000000000,
  0x40000000000000000000000a0000000000000060000000000000000180000000000000,
  0x2e0000000000000120000000000000000000000000000000,
  0x300000000000000000000000000000000c0001e000000000000000000000,
  0x280001826000000000000000000000000000006000000000000006000000000001800000000,
  0x30000000000000018000000000006038000480000000000000000e0,
  0xc00000000000000000000000000000000000000000000000000000000000000010000000,
  0x1000000000000001000000000000000000000000000000000000000000003000000100,
  0x20000000001000000000000000000000000000004000000000,
  0x4000000180400000000000000000000000000300000004000000000400000000000,
  0x4000040000000800000000000000000000000000000000000000000000000000020,
  0x400000000000000000000000000000000000008000000000000000000000c00000000000,
  0x80000000000000080000000000000000000000000000,
  0x4000000000000000000000000000000000000100000000000040000000000000000],
#[0x800008000000000000000120000000000010000000000000000000,
  0x1800000000000000000000020001200000000000000000000000000000000000068000000e000000,
  0x6000000000480000000000000000003800000060000000002000000000000000000000,
  0x8000000000000000000000000800000000000600000000020000000000018000000000000000020,
  0x180000000000000000000004000000000000000000000000e00000000000000000000000000,
  0x200000000000000100000000000000080000002000000380000800000000000000000000000,
  0x80000200000000000000000000000000,
  0x2a000000000000000000000080000008000000,
  0xa000000,
  0x140,
  0x10000000000000000000000000000000000000400000000040000000000000000000,
  0x70000001600000000000000000000000000001e0000000000000040000000000000000,
  0x12000000000001000000000000000000000000b0000000000000000000000000000000000001c0,
  0xc00000000000000000006000000000000000000000000000000000000000000000000000,
  0xc000000000000000000000,
  0x60000000000000000000000000000000060000007000000000],
#[0x6000000000000000018000000000004000000000000000000000000400006000000,
  0x24000000000000000000000000007000000000,
  0x180000000008000000000000000000000000000000000000000000000000000e0000000000018020,
  0x8000000000000000000280000000000000000000000000000380000000000000000000000028000,
  0x2800000060380000800000000800000002000000000000000000000000002800000000,
  0x180c0000000000000000000000000000000000600000000060000001800000020000000000000000,
  0x10000080000002000000000000000008000000000000000000000200000000000,
  0x20000000004000000000000006000000000000000000000080000000000040000000008000000,
  0x8000000000000000000000000000030000000000000000000000001800000000000000000000000,
  0x800000008000,
  0x2000000000000000000000000000000000000000000000002000000,
  0x1800008000000001c0000000000000000000000000050000000000000000000003402000000000,
  0x2800000000000001a000000000000000000000000000018060000200000008000000,
  0x30000000c0200003000000000,
  0x600000000000000000000000000001600000000000000000000000080000000000000000,
  0x180000006000000000000000058000000200000000000000000000018000000600002000000],
#[0x300000006000000000000002000000000000000000080,
  0x8060000000000008000000001800000000000000800000000000000000000000000002000020000,
  0x8000000000000000000000000000000000000200000000000000000000000000,
  0x80000800000000000000000000000000000000000020000000000000000,
  0x80000000000000000200006000000280000000000000000200002018000000e0000000000000000,
  0x8000000000000008000000202800000000000200000000000000a008000000000000000000,
  0x12000000001000000000000000000000000000d800000000380000002000000000005800000000,
  0xa0000004000000000000000000028000000c00000000000000200000000000,
  0x10000000000000000000001e00000000000000000000000000000000000000000000000000010000,
  0x4816000000000000000000120400000000000000000000000000040,
  0x400000000000000000000000000000000000010000000000000000040,
  0xa048000000000000000000100000000028000100000000000000000000000000000,
  0x80000000000000000000000004000000000002000000000000000000000000180000000000000,
  0x3000000000000400000000000000000000000000000800000000000,
  0x10000000000000050000000000008000000000000000000000000c00000010000200000000000000,
  0x1000000000000000008000000000000000000080],
#[0x60000600000010000000a00000000000000000000000040,
  0x8000100000000000000000000000000000000000000000000000000000000000000000000008000,
  0x2000000000000000000000000000000000020100000802000000000000800000000,
  0x1000000000000001000000000000000000000020000200000000000,
  0x4000000000200000000000000000000000000,
  0x80000002000000000001000000000,
  0x70000000000000038000000000000000000000000000018000000000800000020000000000008060,
  0x140000000000000000000000000000000001c078000000000000070000000200002000000,
  0x800000260000000000000000000001800000000000000000000120000000000000140,
  0x20000000000000000000000000000000000000000000000,
  0x180000000000000000000000000000,
  0x80000000000000000000000000000000000800000000180000000000000,
  0x800008080000000000000000000000000000020000005000018000,
  0x4000000000600000000000000000000000000002200000000000,
  0x1000000000400000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000],
#[0x4020000700000000000000000000000000000200000000000000001800000000000,
  0x200000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000,
  0x100000000018000000000000000000000000004030000000000004000000000000000000000,
  0x100001010000000000000000000000000000000000040000001800000000,
  0x40000000000000000000000000040000000000000000000000000000000000000000000000040,
  0x1800000000000000400000000000300000000000000000000000000000000000000010000,
  0x6000000000000000000000000000000000020000001800000000000000026000000,
  0x200000008000180000000000000480200000008000000e0000000000000000000000000000000,
  0x28000000000012000000000000000000000080200000000000000000000000000280000000098000,
  0x180000010000060000000002000000000000800000000000000000000000500003800000020,
  0x200000008000000000000000000000a00000000000,
  0x2008000000600000000000000000000000000000000000000000,
  0x18000001000000008000000600000000000000000000018000080c000000,
  0x1800000000000200000000000000000000000000,
  0x80000000000000000000000000000000e00000000000180000000000000000000000008000],
#[0x22000000000000000000280000000000000000000000000000000000000000000000,
  0x200000000068000000000000000000300000000000000000000000000000500000000000000000c0,
  0x1a00000000000000000000000000001800008000000000000018000000,
  0xc000000000000000000000000000000000000000000000000080,
  0x200000000000000000000000000000000800010000000000000000000000002800028000,
  0x300000000000000080000000000000000000000000000000200002018000,
  0x60000000800000000000000000000000000000002000000000000000000040680000000000000,
  0x400000008000000200000020000000000000000020000000000010000000200800000000,
  0x200000008000000000000008000,
  0x80000000000000000002806000020000000000000000000000006000000000000000000000,
  0x1c05800000000000000000000060000200000000020000000000000020000000800000000,
  0x2000000000000018000000000000000000000000000000008000000000002000000,
  0x600000000000000a0000000000000000000000000000060000000000000000000000806000000,
  0x1200000000000000000000000000080000000000000000a0,
  0x28000000000000000000001200004000000000000006000000000000000000000,
  0x6000000000000000000000000001000000000],
#[0x40000000000000000000000000000000000001800000000000000000000000,
  0x180000000010000000a00000000000000000000000000,
  0x14000000000004000000000000000000000000000000000000000,
  0x40000000000010000000000000000000000000000000000000003000000000000000000000000,
  0x10000000000000000000600000000010000000000000000000,
  0x380000000000000000000000000000000004800000000000004800000000100000000000000,
  0x10040000000000000080000000000000000000000000000000,
  0x80000008000000000400000008000000000000048000000000000000000,
  0x40000000000000000000002000000000000000000000000000e0,
  0x8000000002000000000,
  0xa00000000000000000000000000380400000000000000000000000000,
  0x800000000000001800000020000000000000020000e0000000800000000000000000000080,
  0x600000018000000000000000000000000000000060000000000018000000000000000120,
  0x580e00000000000000000000000000000000000038000000000000000000080600000000000,
  0x1800000120000000000000000000000000000000000000000000000000000812000000,
  0x8020000000000008000001000000000000000000800000000000000000000000],
#[0x400000000000000400000000000100000002000000000000002000000000000000000000,
  0x2000000000000000000080100000000000000000000000000000000000002000000,
  0x8000000000000010000000000000000000000000000000020,
  0x10000000000006000000000400000000000000000000000000000000004010000000200000000000,
  0x80000000000000,
  0x10000000301000000000000000000000000000000000010010000000000000000000000c0,
  0xc020000000000000000000100000000000000000000000000000000000008000000,
  0x100000000000000000000000000000000000000000040100001000000000,
  0x20000000000000000000000c00000000000,
  0xa00000006028000000000000040000000000010000000000000000000000001000000028000,
  0xa0180000024000000000000000000000280000000000000,
  0x1c00000000000000001800000000,
  0x600000000000000000000000000001000000000000001000000000000000000000000000,
  0x6000000100002000000100000003006000000,
  0x202800000000000000000000000000600000008000000000000000060,
  0x80000000000000280000000048000000000000000000000000000000000000000000000000],
#[0xe00000000060000000000000000000000000000000000000000000000000a0380000000000020,
  0x4000000180000000000000000a0000607000000000000000000000000000000000008000,
  0x200002000000000000000000000000000000000000000000000000000000000000000000,
  0x40000001800000020000000000000000080002800000000000000000000000000000000000000,
  0x20000000000000000000000001000000000000000000000000,
  0x8000000000000000000000200000000000000400000000000000400000018000000000008000000,
  0x14000000000000000000000000000000000000080000000000000000000000000000,
  0x98000000000000000080000000000000000,
  0x500000000000000001c000000000000000000000000000000000000000002000000080e0000,
  0x160580000000000000000000000000000000000000000000,
  0x30000000003000000000000000000000000000000000000000000800000000000000000000000000,
  0x8000000000000010000100000000000000000000000000000000000000000000000400000000000,
  0x2000000000000000000000000000000000000,
  0x80000a00000010000,
  0x80000000000008000000000800000000000000000000000001c008000080000000000000,
  0x60000000000000000000000000000020080000000000000000000006000000000000002000000],
#[0x28000000000000000000000003800000000000002800000000000000000000000000200000000060,
  0x80a0000000000000000000a00000000000000e008000000000000068000,
  0x7002000000000001800000000000000000000000000002800000060600000000000000,
  0x20000000000000020001000000000000000000000000100000201800000000000000000000000,
  0x6000000000000000028000000400006000000000000000028000,
  0x100000000000000000280001800000000000000000000000180000000000000000000000000000,
  0x60000000000000000000000000000000000003000000000001000000010000,
  0x28000000400000000000000000000000000000c000000400000000000000000000000018000,
  0x600000000000000000000000000000a0100006800000000000000000000000000000004000000,
  0x10000000000000000000000000000000000000800000010000000000000030040000000000000000,
  0x3000000000000000000000000001e00000000000000000000000140000c000000100000000010000,
  0x8000000000000000000000000000000000000000000000000000000003000000000,
  0x80000000000000000000000000000000000000000000040000000000000000000000000040000,
  0x200000008000000000000000000000000000020000000400004000000,
  0x2000000000000000002000000000000000000020080000000000000000002000000000,
  0xc0000000000000000000001800000000000000800010000],
#[0x2000000000000000000000000000002000000000000000010000000000004000000,
  0x20000000002000000000000000000000000000000000000000000000000020,
  0x20000600000000000000001800000000000000800000000000000000000000,
  0x600000000000000200000000000000000000000000000000024038000,
  0x8000000000000000000000000000000000000000000000000081a000000000001800000060,
  0xa800048000000000000048000000000000000160000000000000000,
  0x20000000a00000000000000000000000000080200000018000000000000000000,
  0x300000000000000000000000000000200000000000000,
  0xa09800000000000000000008000000000000000000,
  0x800000000000000000800008120000c000000080000000028000,
  0x800000000000000000000000000000002000000000000000000000,
  0xc00000000000000a018000003e0000000000000000000000000038000,
  0x10000000000000000000000000004000000000c00000000000500000000000000,
  0x4000000000000000000000000000000000000000000000000000,
  0x40000001000000080000000000000000000000000000000001400000000000,
  0xc00000000000000000000000000000000012000000000000000000000],
#[0x40000000000000000000000000000040000001000000000000000000000000,
  0xa000000000000000000000000400000000000000000000000000000000000000000000a0,
  0x1800000000000000000000000000000400000048000100000000000000,
  0x1200000000000000000000000000000a0000000000000000,
  0x80000000000000000000000000010000000003000000000000000000000000,
  0x8000000000006000000080000000000000080000000000000000200002000000,
  0x200000018000000e008000000600000000000000200000000000080000000000000000e000000,
  0x8020000004800000000000000000000000000001800008060000000000000000000000000000000,
  0x80e00012000000000000000000000000200000058000000000000000000280000000008000,
  0x6000000000200000000000280c000000,
  0x2000020000000000000000000000001000000060000000000000000000000000000000,
  0x1600000000000000000002000000000000000000000000000000000000000000000000000,
  0xa0000000002000000000000000000000080000000000000000000000000000100000000000000,
  0x1800000000000000000000000000000000000000000000000008000,
  0x30000000000000000000000c000000000000004000000,
  0x700000000000000000000014000000000000000000000600005000000000500000000000000],
#[0x1e0000000000000000000000000050000000000000000000,
  0x40000000000000000000000000024000000000000000000000501400000030000580000000000000,
  0x8000000000000000000000500000000000000000003800000000,
  0x1000000000000,
  0x80400002000000000000000000000100000000010000,
  0x200000000002000000000000000000000000000000000000000000004000000,
  0x300000000000000000c0000200800020000000000000038000000000000008000,
  0x180200000000000000000000020000000000000000000080000000000000000000000000000,
  0x380a000000000000000000000280000000000000180000006000000000000800000000,
  0xa0000000000000000000002800000000000000000000000000e00000048000000600000000000,
  0x28000000000006000000280000000000000000000000000000000000000000000,
  0x80000000000000000001800000020000000002000000000000802000000,
  0xa00000000000000000800000000,
  0x6000000000400000000000000400000000000000000000000000000000000010000,
  0x100000000000040,
  0x1e03000000040000000000000000000000000010040000000000000000001a01000000000],
#[0x48000000e00000000000100000000000000000000000018000100000000018000000000004018000,
  0x80000000000000040000000000000000000000000000000000000000000000,
  0x400000030000000800000040000000003000000000000000000000000,
  0x8000000001a00000000000000000000000000000000000000000000000000030000,
  0x40000000000000000000000000000000000004800000000000001000000000000000000000040,
  0x80000000000000000000000000000000000001000010000,
  0x1600002000000000000000000000000000000000000000200000000000000200000000000,
  0x800000000000000000000020000000000000000000000000000000000002000000000,
  0xa800000000000000800000000000000000000060000000000000000000000000000000,
  0x180000000000000000200002000000000000000000000000600000000000000000000000000,
  0x20000000000000000080000000000020080000800000200000000000000000000000002000000,
  0x600000008000000000000000000000000000000120,
  0x800000020000600000048000000000800018000000000000000000001e000000000000006000000,
  0x1e000000500000006000000000000000000000000000000000020,
  0x8000000c00000000000000000000000000000003800000000001000000000160,
  0x200000000000200000000000000000000000000000180000000008000100000000000000],
#[0x2000000000000000000000000000000000000000e000000000000800000080000000000000000,
  0x600000000000000000000048000000000000000000000000000020000,
  0x100000000000000000400000000000000000006000000100000000000000000000000000000,
  0x2010000000000000000000180e000000000000004000000000000008000040,
  0x30000000000000030000000400000000000000000000000000000000000010000000000000000000,
  0x50000000000000000000000c00000000000,
  0xc0000000000000040000000000000180000000000000000000002000000000,
  0x100000000000000000800000000000c0000000004800000000000003000000000000000000000000,
  0x28000000000000000000000000000000000000000000000000200800000000000,
  0x48040000000000040000000000000000000000000000000000000000000000000000a0,
  0xc80a00000000000000c0000000000000000000000000000000000400000000000000000000000040,
  0x100000000000000000000000000000000000000000000,
  0x280000000000000000000000000000000002804000000100000000000000000000000000000,
  0x1e00000018000000000000000000000000000000000000000000000000000000004000000000a0,
  0x200000000000180000024000000000200000018000000600000000000000000000008000,
  0x80000000000060000000000000000000000800000000000000800000020380000000000000],
#[0x202800000000000600000000000000000000000000000000000008000000000000088000,
  0x180000000000000000000000040000080600000000000000000000008000001200002008000,
  0x100000000000000000000000000000000000000000000000000006000000180005800000000,
  0x80000000000000000000000010000000000000000000000000000008000000a0,
  0x18000000000006018000080000000018000000000000000000280000000000000000000000000000,
  0x580000000000000000000000000000000000000000020000000800000000000000000000000,
  0x160000000000000000000000000018000000000000000000000000000000060000000000000000,
  0x30000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000000003020000000,
  0x20080000000000000000000000000060000000000000000000000000000070140,
  0x20000000000000000000400000000000000000000000000000000000000000000000000000020000,
  0x800000000020000400000000000000000000000000000a0000000000000000000000008000000,
  0x200000000000000000000000000000000000010000000000000010000000000000000000,
  0x8000000000000000000080000002000000000400000000000000000002000000000000000000000,
  0x140000000006000000000000800000000000000000000000,
  0x20000000400000000000000000000000000000000000000100000000000000000000e00800000000],
#[0x6000000000200000000000000000000000000000200000000000100000000000000,
  0x800008000000200000000000000e0080000000000000000000800000000000000000000060,
  0x18060000000000000000000002800000000000000000000000000000000078020000001800000000,
  0x38000000000000000000080000002008000001600000008000000600000000000000000000000000,
  0x20000000000000000000000000000000000000800000020000000000000000,
  0x6000000000000000000000000000000018000080c00000000000280c0,
  0x1200000000000000000000000000000000000000000000000000000000000000006000000,
  0x60000001800000000000000000000000000000000000000,
  0x100000600000018000000000000000000000000000040000000000000000000000005800030000,
  0x7800000060001200000000000000002800018000000001800000000000000000000000001a000000,
  0x100000000000000001c0000000000000000000400000000000000000000000000000a0,
  0x1e0000000000010000000000000000000000000000000000000000000000000,
  0x40000000800000000000001000000040000000000004000000000000000000000,
  0x4000000400004800000000000000000000000500000000000000000000000000000,
  0x28000000000000030000000000000000000000002000000000,
  0x400000000000000000000000000100200000000000000200000000000],
#[0x1800000000100000000000000000000000000000000000000000000000000000000000,
  0x800000000000001000000000000800000008000000000000000000,
  0x6000000000000000000000000000000000000080000000000000000400000000000,
  0x18000080000000000000000000004000000000000000000000000200000000000001c000000,
  0x20000000000090000000001800038000000000000000000000001800000000000000000000000,
  0x1800000060000000000000000000e000000000000012000000000200000000000,
  0x8000000000000000000000200006000000000e000060,
  0x1000000008000000003800000060000600000008000001200000000000000000000000000,
  0x200000018000000000002000000000000000000000000000000038000,
  0x20000000000000000000000000000000000000000000000080000006000000,
  0x8000000000000000000000000800000000000200000000080,
  0x2000000000000000000000080000000000000100600000000000080000000000000,
  0x80000000000000000000800000000000000000000000000000002000000000000000000000,
  0x0,
  0x4000000000000000040000000000024000000000000000000000002200000000000,
  0xc000000000000000000000000005000000000],
#[0x40000000000000000000000000000100000004000000000,
  0x1000000000000000000012000000001000000010000,
  0x180000000000000000000000000000000000000000000000000006000000000000000000000,
  0x600000060000000001800000000000a00000000040000c00000028000,
  0xa000000000000000000000000000000000000000000000000000,
  0xa0000000000000120100000028000000,
  0x1800028000000400000000000000000000018000,
  0x280000002000000000a00000000000680200000008000000000000000000000000000000000,
  0x80000806000000000000000000000000001802000000000006800000000280000000000120,
  0x120000000000000000000000000000000000000000000020000003800028000000000000000000,
  0x18000000200000000000000000000000000580000000000000000000000008000080000000000000,
  0x2000000000000000008000580c0000c00000000060000000000028000000e0000000000000000,
  0x200000000000000000000000000000000000000000000000000010000000000000000000,
  0x8000000000000000000000000000008000000000002000000000000000008000000000000000000,
  0x800000000000c0000002008000000000001004000000,
  0x800000000000000000000000000000000010000000000000000000],
#[0x100000000000000000000000000000280000000000000000000000000000,
  0x80000000000000000000800000000140000c0000000000000000000000000000000,
  0x20000000c00000000000002400000000000000c00000050000000000000000000,
  0x300000000000000a0000000000024000000000000000000000000000000000000,
  0x20000000002000000000000c00000000000000c0580000000000000,
  0x180600000000000000000000000000000000000000000000c0000803000000000,
  0x180000000000000000000000000000300000000000000000200000000000,
  0x80000000000020000000000000000000000000000000000000000000000000000000000080,
  0x6008000200000000000000000c0000000000000000000800000000000000000000000000,
  0x20000000000000000000000000000000000000000000000000000000000000000000000002020000,
  0xe00000010000000c000000000000000000000180000000000000300003000000000,
  0x8000000200000000000000000000000000000200000028060000000000000000000000000018000,
  0x2000000000000000000000001c00000000000000000000000000000a00000000000,
  0x1800000000000000002000000280000000000000,
  0x40000000a00000000060000000800000000000000000000000000000000028000,
  0xc000000000000010000000080000000000000],
#[0x5800000000000000000000000100000006000040000000000000000,
  0x7000000000001600000000000,
  0x300000000000000000000004000000000000000018000000600000000000000000000000000,
  0x1a0000000000000000000000000000000b00000000000000,
  0xc00000000000000000000000000001400000000000000000000000000000a0000000000000040,
  0x40000000000000000000000000008000000000000000060000,
  0xc0000001010000000000000004000000100000000000000000000000000080,
  0x1000000000000000000000000000000000030000000000000000000000000000000000,
  0xc00018010000000000000000000001400000000000000000000000000000000000000000,
  0x300000000000000000000000000000000001000000000000002000000120000002000000000,
  0x1800000000000000000000000,
  0x200000000000000000000000000000000000008000000000002000000,
  0x2000000000000000018000000000006000000080000000000000000a000000180000000000000,
  0x1000000000000800000000020000000000000000000000000000040000000000008080,
  0x782800000018000000000002000000000e00000000000000000000000000000000000000000,
  0x60000000000000000000000000000000000e0000000000000060000000000000000],
#[0x180000000000000001a000000700007000000000000000000000060a800000000000000000000000,
  0x180000000008000000000000000000000000016000000000200018000000,
  0xe000000000001800000000000000000000020000000000000000,
  0x40000000000000000000000000008000000001800000000000000000000000000602000028000,
  0x80000000000000000000000008000000000000000000000000000000000000000000000000,
  0x4000000000001800000000000002000000040000000000000000,
  0x80000000000000000000000000000000000200000000000000402800000000,
  0x8000000600000000000080000006000000000800000000000000000000000000000000000000000,
  0x4000040000000000000000000000000000000000000000000000,
  0xc00000000000000000000000000000000000000000000000000000000000000000030000,
  0x20000000000000000000100000000000000000000000000000000000000000000,
  0x100000000000000100000000000000000300000000000000,
  0x2800000000000000000000000000400000000000000000000000000000002000000000,
  0x1200016000000000000000000000000c00000000000,
  0x1800000000000000000000000000000000000000000000000000000000000000000000,
  0x2800000000000600000000000000000000000000000000000000000000a00000000000],
#[0x60000000000000000000000000000010000000000000000000280600006000000,
  0xc0000000000050000000000000000000000000000000000000000000000000000a0,
  0x200000000000000000800008060000000800000000000200000000060000000000060000,
  0x80000000000000000000000000000000000000018000000000002048000,
  0x200000000000000000000000020000000000000000000000000000000001e000000000a000060,
  0x20000000000000000000000000000000000000800008000001a00000000000000000000000060,
  0x28000000000000018000000000000000000000200000000000000000000000000280000006000000,
  0x80000000000000000000002000000180000000000000000000000000020,
  0x880000000000000000a0000001800000000000000000000000000000000000000000000000000000,
  0x80000000000000000000000000000000000002000000000000000008000000200000008000,
  0x180000000000000000000000000000080000000000000000000000000000000002000000000,
  0x8160000001800008000000000000000000000600000000000000000000000000000003000000000,
  0x14000000000000014000000000800000000000000000000000000,
  0x80000000000000000600003000000180000000000000000,
  0xa8000000c020000000c0000002000000000000000000000000,
  0x30000580000000000000580000000000000000000000000000300000000000000],
#[0x3800000000000000000000000200000000000000000000000000000,
  0xa0000000000000000000000000000000000000000000000000000000000000,
  0xa00000000000000000000000000000200000008000100000000000000000200000000000,
  0xa000000000100000800000000000000000000040000000004000000,
  0x180000000000000000000002000000000000200000000000000000000000000,
  0x400008000000000000000050000000000000000000000000000000000,
  0x180000000000120000000002000000000000000000000180000000000000,
  0x1800000060000200000078000000000000000000000000000018020001200000000000,
  0x48000000000002000000000600006000000000000000000000000000000008000,
  0x20000000000000060080000000000000580000000000020000000000000000180000006000000,
  0x28040000000800000000000a00800000000000000000048000000000000018000000000800018000,
  0x100000000000000000000004000000000000000028000180000000000000000000000000000,
  0x580600000000000000000012000000000000000000000000a000000000000006000000,
  0x10000001004800000000000000000000000000400000000000000000000000000,
  0x10000000c00000000000000000000000000,
  0x160000000000000000000000000000000000001800000000000000000000000000000000000000],
#[0x220000000000000000000000000000000000400000000000000000000000000000000000000000,
  0x101400000000000000000000000000000000000000000,
  0x680000000000000000000000000000000000000000000300004000000000000000004000000,
  0x6000000000000000000000000000000000000000000000000040000000000000000040,
  0x400000000000000000000000000002000010000000380000000000000,
  0x20000002806000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000000000,
  0x600002000000180000000000000000000000000000,
  0x1000000000000000002000000000000000000000000002000000000000000000000000,
  0x8000000a0000000000000000000001800000000,
  0x48000002000800078000000003800000000001a008000000000000000000000600000038000,
  0x20000000000000000000000800000000000000000000000,
  0x80000000000000000e0000000000000000000000000000000000000000038000001200000048000,
  0x80600000000000000000000000000000000000000000000000000000000000000002000000,
  0x4000000000e000000000000000000060000000000000000380000000000000180000000000000,
  0x40000000000008000000000800008000000000000000000000000000000000],
#[0x100000000000000000000000000000000000000000000000000000000000000000000000000,
  0x40000000000000000000000002000000000000000000000000000000000000000000000000000,
  0x20000000000000000000000000008000000000000000060000200000008000000000000000020,
  0x6000000000000000000000180000000000000000000000000000000000000010000,
  0x2000000000000000000000020,
  0x400000000000000005000000000000000000000000000000000000000000000000000000,
  0x100400034000000000000000000000000000014010000,
  0x700000000000000000001000000000000000008000000000000000000000,
  0x600004028000000000012000000000000000010000b0000000000000010000000000000000000,
  0x280000006000000180000000000000000000000000000000000000000000000000000000000,
  0x3000000000000000000000240180000000000000000000000000000,
  0x40000001000000000000000000000000000000005800000000000000000000000,
  0x500000000000000000000000000000000000000030000000000000000000,
  0xc00000000000001800000000000a0000000a0000000000000000000000000000000,
  0x18020000000000000020000000000000000000000000018000000000000000000000001000098000,
  0x600000000000000000000008000000600000000000],
#[0x4800000000000001800000060380000000000000880000000000000,
  0x140000000000008020000000800000020000000000018000000000000000060,
  0x30000000000000000000080000000000000000000000000000000200002000000000000000050000,
  0x40000000004000000000000800000000000000000000000000000000000000080000000000000,
  0x20000000000000000000000800000000]
]
private def codeAt (n : ℕ) : ℕ :=
  ((witnessCodeGroups[n/1024]!)[(n%1024)/64]! >>> (5*(n%64))) % 32
private def witnessCheck (n : ℕ) : Bool :=
  if 5 ≤ n then if primeTest n then
    let b := Nat.sqrt n + 1 + codeAt n
    let h := n / b
    let l := n % b
    let q := l*b+h
    decide (1 < b ∧ b < n ∧ 0 < h ∧ h < b ∧ l < b ∧
      (h ≠ 1 ∨ l ≠ 1) ∧ q ≤ 104729) && primeTest q
  else true else true

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part0 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*0+64*i.val+j.val < 104730 →
      witnessCheck (256*0+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part1 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*1+64*i.val+j.val < 104730 →
      witnessCheck (256*1+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part2 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*2+64*i.val+j.val < 104730 →
      witnessCheck (256*2+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part3 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*3+64*i.val+j.val < 104730 →
      witnessCheck (256*3+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part4 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*4+64*i.val+j.val < 104730 →
      witnessCheck (256*4+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part5 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*5+64*i.val+j.val < 104730 →
      witnessCheck (256*5+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part6 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*6+64*i.val+j.val < 104730 →
      witnessCheck (256*6+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part7 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*7+64*i.val+j.val < 104730 →
      witnessCheck (256*7+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part8 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*8+64*i.val+j.val < 104730 →
      witnessCheck (256*8+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part9 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*9+64*i.val+j.val < 104730 →
      witnessCheck (256*9+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part10 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*10+64*i.val+j.val < 104730 →
      witnessCheck (256*10+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part11 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*11+64*i.val+j.val < 104730 →
      witnessCheck (256*11+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part12 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*12+64*i.val+j.val < 104730 →
      witnessCheck (256*12+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part13 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*13+64*i.val+j.val < 104730 →
      witnessCheck (256*13+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part14 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*14+64*i.val+j.val < 104730 →
      witnessCheck (256*14+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part15 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*15+64*i.val+j.val < 104730 →
      witnessCheck (256*15+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part16 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*16+64*i.val+j.val < 104730 →
      witnessCheck (256*16+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part17 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*17+64*i.val+j.val < 104730 →
      witnessCheck (256*17+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part18 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*18+64*i.val+j.val < 104730 →
      witnessCheck (256*18+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part19 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*19+64*i.val+j.val < 104730 →
      witnessCheck (256*19+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part20 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*20+64*i.val+j.val < 104730 →
      witnessCheck (256*20+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part21 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*21+64*i.val+j.val < 104730 →
      witnessCheck (256*21+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part22 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*22+64*i.val+j.val < 104730 →
      witnessCheck (256*22+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part23 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*23+64*i.val+j.val < 104730 →
      witnessCheck (256*23+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part24 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*24+64*i.val+j.val < 104730 →
      witnessCheck (256*24+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part25 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*25+64*i.val+j.val < 104730 →
      witnessCheck (256*25+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part26 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*26+64*i.val+j.val < 104730 →
      witnessCheck (256*26+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part27 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*27+64*i.val+j.val < 104730 →
      witnessCheck (256*27+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part28 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*28+64*i.val+j.val < 104730 →
      witnessCheck (256*28+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part29 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*29+64*i.val+j.val < 104730 →
      witnessCheck (256*29+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part30 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*30+64*i.val+j.val < 104730 →
      witnessCheck (256*30+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part31 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*31+64*i.val+j.val < 104730 →
      witnessCheck (256*31+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part32 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*32+64*i.val+j.val < 104730 →
      witnessCheck (256*32+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part33 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*33+64*i.val+j.val < 104730 →
      witnessCheck (256*33+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part34 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*34+64*i.val+j.val < 104730 →
      witnessCheck (256*34+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part35 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*35+64*i.val+j.val < 104730 →
      witnessCheck (256*35+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part36 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*36+64*i.val+j.val < 104730 →
      witnessCheck (256*36+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part37 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*37+64*i.val+j.val < 104730 →
      witnessCheck (256*37+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part38 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*38+64*i.val+j.val < 104730 →
      witnessCheck (256*38+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part39 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*39+64*i.val+j.val < 104730 →
      witnessCheck (256*39+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part40 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*40+64*i.val+j.val < 104730 →
      witnessCheck (256*40+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part41 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*41+64*i.val+j.val < 104730 →
      witnessCheck (256*41+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part42 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*42+64*i.val+j.val < 104730 →
      witnessCheck (256*42+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part43 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*43+64*i.val+j.val < 104730 →
      witnessCheck (256*43+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part44 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*44+64*i.val+j.val < 104730 →
      witnessCheck (256*44+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part45 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*45+64*i.val+j.val < 104730 →
      witnessCheck (256*45+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part46 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*46+64*i.val+j.val < 104730 →
      witnessCheck (256*46+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part47 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*47+64*i.val+j.val < 104730 →
      witnessCheck (256*47+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part48 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*48+64*i.val+j.val < 104730 →
      witnessCheck (256*48+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part49 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*49+64*i.val+j.val < 104730 →
      witnessCheck (256*49+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part50 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*50+64*i.val+j.val < 104730 →
      witnessCheck (256*50+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part51 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*51+64*i.val+j.val < 104730 →
      witnessCheck (256*51+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part52 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*52+64*i.val+j.val < 104730 →
      witnessCheck (256*52+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part53 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*53+64*i.val+j.val < 104730 →
      witnessCheck (256*53+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part54 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*54+64*i.val+j.val < 104730 →
      witnessCheck (256*54+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part55 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*55+64*i.val+j.val < 104730 →
      witnessCheck (256*55+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part56 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*56+64*i.val+j.val < 104730 →
      witnessCheck (256*56+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part57 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*57+64*i.val+j.val < 104730 →
      witnessCheck (256*57+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part58 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*58+64*i.val+j.val < 104730 →
      witnessCheck (256*58+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part59 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*59+64*i.val+j.val < 104730 →
      witnessCheck (256*59+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part60 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*60+64*i.val+j.val < 104730 →
      witnessCheck (256*60+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part61 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*61+64*i.val+j.val < 104730 →
      witnessCheck (256*61+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part62 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*62+64*i.val+j.val < 104730 →
      witnessCheck (256*62+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part63 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*63+64*i.val+j.val < 104730 →
      witnessCheck (256*63+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part64 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*64+64*i.val+j.val < 104730 →
      witnessCheck (256*64+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part65 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*65+64*i.val+j.val < 104730 →
      witnessCheck (256*65+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part66 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*66+64*i.val+j.val < 104730 →
      witnessCheck (256*66+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part67 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*67+64*i.val+j.val < 104730 →
      witnessCheck (256*67+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part68 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*68+64*i.val+j.val < 104730 →
      witnessCheck (256*68+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part69 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*69+64*i.val+j.val < 104730 →
      witnessCheck (256*69+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part70 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*70+64*i.val+j.val < 104730 →
      witnessCheck (256*70+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part71 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*71+64*i.val+j.val < 104730 →
      witnessCheck (256*71+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part72 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*72+64*i.val+j.val < 104730 →
      witnessCheck (256*72+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part73 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*73+64*i.val+j.val < 104730 →
      witnessCheck (256*73+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part74 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*74+64*i.val+j.val < 104730 →
      witnessCheck (256*74+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part75 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*75+64*i.val+j.val < 104730 →
      witnessCheck (256*75+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part76 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*76+64*i.val+j.val < 104730 →
      witnessCheck (256*76+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part77 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*77+64*i.val+j.val < 104730 →
      witnessCheck (256*77+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part78 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*78+64*i.val+j.val < 104730 →
      witnessCheck (256*78+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part79 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*79+64*i.val+j.val < 104730 →
      witnessCheck (256*79+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part80 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*80+64*i.val+j.val < 104730 →
      witnessCheck (256*80+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part81 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*81+64*i.val+j.val < 104730 →
      witnessCheck (256*81+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part82 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*82+64*i.val+j.val < 104730 →
      witnessCheck (256*82+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part83 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*83+64*i.val+j.val < 104730 →
      witnessCheck (256*83+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part84 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*84+64*i.val+j.val < 104730 →
      witnessCheck (256*84+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part85 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*85+64*i.val+j.val < 104730 →
      witnessCheck (256*85+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part86 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*86+64*i.val+j.val < 104730 →
      witnessCheck (256*86+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part87 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*87+64*i.val+j.val < 104730 →
      witnessCheck (256*87+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part88 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*88+64*i.val+j.val < 104730 →
      witnessCheck (256*88+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part89 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*89+64*i.val+j.val < 104730 →
      witnessCheck (256*89+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part90 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*90+64*i.val+j.val < 104730 →
      witnessCheck (256*90+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part91 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*91+64*i.val+j.val < 104730 →
      witnessCheck (256*91+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part92 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*92+64*i.val+j.val < 104730 →
      witnessCheck (256*92+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part93 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*93+64*i.val+j.val < 104730 →
      witnessCheck (256*93+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part94 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*94+64*i.val+j.val < 104730 →
      witnessCheck (256*94+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part95 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*95+64*i.val+j.val < 104730 →
      witnessCheck (256*95+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part96 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*96+64*i.val+j.val < 104730 →
      witnessCheck (256*96+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part97 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*97+64*i.val+j.val < 104730 →
      witnessCheck (256*97+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part98 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*98+64*i.val+j.val < 104730 →
      witnessCheck (256*98+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part99 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*99+64*i.val+j.val < 104730 →
      witnessCheck (256*99+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part100 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*100+64*i.val+j.val < 104730 →
      witnessCheck (256*100+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part101 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*101+64*i.val+j.val < 104730 →
      witnessCheck (256*101+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part102 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*102+64*i.val+j.val < 104730 →
      witnessCheck (256*102+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part103 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*103+64*i.val+j.val < 104730 →
      witnessCheck (256*103+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part104 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*104+64*i.val+j.val < 104730 →
      witnessCheck (256*104+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part105 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*105+64*i.val+j.val < 104730 →
      witnessCheck (256*105+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part106 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*106+64*i.val+j.val < 104730 →
      witnessCheck (256*106+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part107 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*107+64*i.val+j.val < 104730 →
      witnessCheck (256*107+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part108 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*108+64*i.val+j.val < 104730 →
      witnessCheck (256*108+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part109 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*109+64*i.val+j.val < 104730 →
      witnessCheck (256*109+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part110 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*110+64*i.val+j.val < 104730 →
      witnessCheck (256*110+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part111 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*111+64*i.val+j.val < 104730 →
      witnessCheck (256*111+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part112 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*112+64*i.val+j.val < 104730 →
      witnessCheck (256*112+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part113 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*113+64*i.val+j.val < 104730 →
      witnessCheck (256*113+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part114 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*114+64*i.val+j.val < 104730 →
      witnessCheck (256*114+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part115 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*115+64*i.val+j.val < 104730 →
      witnessCheck (256*115+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part116 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*116+64*i.val+j.val < 104730 →
      witnessCheck (256*116+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part117 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*117+64*i.val+j.val < 104730 →
      witnessCheck (256*117+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part118 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*118+64*i.val+j.val < 104730 →
      witnessCheck (256*118+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part119 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*119+64*i.val+j.val < 104730 →
      witnessCheck (256*119+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part120 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*120+64*i.val+j.val < 104730 →
      witnessCheck (256*120+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part121 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*121+64*i.val+j.val < 104730 →
      witnessCheck (256*121+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part122 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*122+64*i.val+j.val < 104730 →
      witnessCheck (256*122+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part123 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*123+64*i.val+j.val < 104730 →
      witnessCheck (256*123+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part124 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*124+64*i.val+j.val < 104730 →
      witnessCheck (256*124+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part125 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*125+64*i.val+j.val < 104730 →
      witnessCheck (256*125+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part126 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*126+64*i.val+j.val < 104730 →
      witnessCheck (256*126+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part127 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*127+64*i.val+j.val < 104730 →
      witnessCheck (256*127+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part128 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*128+64*i.val+j.val < 104730 →
      witnessCheck (256*128+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part129 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*129+64*i.val+j.val < 104730 →
      witnessCheck (256*129+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part130 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*130+64*i.val+j.val < 104730 →
      witnessCheck (256*130+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part131 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*131+64*i.val+j.val < 104730 →
      witnessCheck (256*131+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part132 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*132+64*i.val+j.val < 104730 →
      witnessCheck (256*132+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part133 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*133+64*i.val+j.val < 104730 →
      witnessCheck (256*133+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part134 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*134+64*i.val+j.val < 104730 →
      witnessCheck (256*134+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part135 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*135+64*i.val+j.val < 104730 →
      witnessCheck (256*135+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part136 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*136+64*i.val+j.val < 104730 →
      witnessCheck (256*136+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part137 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*137+64*i.val+j.val < 104730 →
      witnessCheck (256*137+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part138 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*138+64*i.val+j.val < 104730 →
      witnessCheck (256*138+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part139 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*139+64*i.val+j.val < 104730 →
      witnessCheck (256*139+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part140 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*140+64*i.val+j.val < 104730 →
      witnessCheck (256*140+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part141 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*141+64*i.val+j.val < 104730 →
      witnessCheck (256*141+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part142 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*142+64*i.val+j.val < 104730 →
      witnessCheck (256*142+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part143 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*143+64*i.val+j.val < 104730 →
      witnessCheck (256*143+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part144 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*144+64*i.val+j.val < 104730 →
      witnessCheck (256*144+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part145 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*145+64*i.val+j.val < 104730 →
      witnessCheck (256*145+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part146 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*146+64*i.val+j.val < 104730 →
      witnessCheck (256*146+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part147 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*147+64*i.val+j.val < 104730 →
      witnessCheck (256*147+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part148 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*148+64*i.val+j.val < 104730 →
      witnessCheck (256*148+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part149 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*149+64*i.val+j.val < 104730 →
      witnessCheck (256*149+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part150 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*150+64*i.val+j.val < 104730 →
      witnessCheck (256*150+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part151 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*151+64*i.val+j.val < 104730 →
      witnessCheck (256*151+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part152 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*152+64*i.val+j.val < 104730 →
      witnessCheck (256*152+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part153 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*153+64*i.val+j.val < 104730 →
      witnessCheck (256*153+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part154 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*154+64*i.val+j.val < 104730 →
      witnessCheck (256*154+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part155 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*155+64*i.val+j.val < 104730 →
      witnessCheck (256*155+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part156 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*156+64*i.val+j.val < 104730 →
      witnessCheck (256*156+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part157 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*157+64*i.val+j.val < 104730 →
      witnessCheck (256*157+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part158 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*158+64*i.val+j.val < 104730 →
      witnessCheck (256*158+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part159 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*159+64*i.val+j.val < 104730 →
      witnessCheck (256*159+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part160 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*160+64*i.val+j.val < 104730 →
      witnessCheck (256*160+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part161 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*161+64*i.val+j.val < 104730 →
      witnessCheck (256*161+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part162 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*162+64*i.val+j.val < 104730 →
      witnessCheck (256*162+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part163 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*163+64*i.val+j.val < 104730 →
      witnessCheck (256*163+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part164 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*164+64*i.val+j.val < 104730 →
      witnessCheck (256*164+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part165 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*165+64*i.val+j.val < 104730 →
      witnessCheck (256*165+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part166 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*166+64*i.val+j.val < 104730 →
      witnessCheck (256*166+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part167 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*167+64*i.val+j.val < 104730 →
      witnessCheck (256*167+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part168 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*168+64*i.val+j.val < 104730 →
      witnessCheck (256*168+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part169 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*169+64*i.val+j.val < 104730 →
      witnessCheck (256*169+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part170 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*170+64*i.val+j.val < 104730 →
      witnessCheck (256*170+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part171 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*171+64*i.val+j.val < 104730 →
      witnessCheck (256*171+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part172 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*172+64*i.val+j.val < 104730 →
      witnessCheck (256*172+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part173 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*173+64*i.val+j.val < 104730 →
      witnessCheck (256*173+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part174 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*174+64*i.val+j.val < 104730 →
      witnessCheck (256*174+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part175 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*175+64*i.val+j.val < 104730 →
      witnessCheck (256*175+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part176 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*176+64*i.val+j.val < 104730 →
      witnessCheck (256*176+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part177 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*177+64*i.val+j.val < 104730 →
      witnessCheck (256*177+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part178 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*178+64*i.val+j.val < 104730 →
      witnessCheck (256*178+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part179 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*179+64*i.val+j.val < 104730 →
      witnessCheck (256*179+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part180 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*180+64*i.val+j.val < 104730 →
      witnessCheck (256*180+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part181 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*181+64*i.val+j.val < 104730 →
      witnessCheck (256*181+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part182 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*182+64*i.val+j.val < 104730 →
      witnessCheck (256*182+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part183 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*183+64*i.val+j.val < 104730 →
      witnessCheck (256*183+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part184 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*184+64*i.val+j.val < 104730 →
      witnessCheck (256*184+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part185 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*185+64*i.val+j.val < 104730 →
      witnessCheck (256*185+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part186 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*186+64*i.val+j.val < 104730 →
      witnessCheck (256*186+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part187 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*187+64*i.val+j.val < 104730 →
      witnessCheck (256*187+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part188 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*188+64*i.val+j.val < 104730 →
      witnessCheck (256*188+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part189 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*189+64*i.val+j.val < 104730 →
      witnessCheck (256*189+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part190 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*190+64*i.val+j.val < 104730 →
      witnessCheck (256*190+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part191 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*191+64*i.val+j.val < 104730 →
      witnessCheck (256*191+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part192 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*192+64*i.val+j.val < 104730 →
      witnessCheck (256*192+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part193 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*193+64*i.val+j.val < 104730 →
      witnessCheck (256*193+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part194 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*194+64*i.val+j.val < 104730 →
      witnessCheck (256*194+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part195 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*195+64*i.val+j.val < 104730 →
      witnessCheck (256*195+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part196 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*196+64*i.val+j.val < 104730 →
      witnessCheck (256*196+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part197 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*197+64*i.val+j.val < 104730 →
      witnessCheck (256*197+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part198 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*198+64*i.val+j.val < 104730 →
      witnessCheck (256*198+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part199 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*199+64*i.val+j.val < 104730 →
      witnessCheck (256*199+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part200 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*200+64*i.val+j.val < 104730 →
      witnessCheck (256*200+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part201 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*201+64*i.val+j.val < 104730 →
      witnessCheck (256*201+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part202 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*202+64*i.val+j.val < 104730 →
      witnessCheck (256*202+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part203 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*203+64*i.val+j.val < 104730 →
      witnessCheck (256*203+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part204 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*204+64*i.val+j.val < 104730 →
      witnessCheck (256*204+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part205 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*205+64*i.val+j.val < 104730 →
      witnessCheck (256*205+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part206 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*206+64*i.val+j.val < 104730 →
      witnessCheck (256*206+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part207 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*207+64*i.val+j.val < 104730 →
      witnessCheck (256*207+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part208 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*208+64*i.val+j.val < 104730 →
      witnessCheck (256*208+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part209 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*209+64*i.val+j.val < 104730 →
      witnessCheck (256*209+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part210 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*210+64*i.val+j.val < 104730 →
      witnessCheck (256*210+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part211 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*211+64*i.val+j.val < 104730 →
      witnessCheck (256*211+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part212 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*212+64*i.val+j.val < 104730 →
      witnessCheck (256*212+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part213 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*213+64*i.val+j.val < 104730 →
      witnessCheck (256*213+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part214 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*214+64*i.val+j.val < 104730 →
      witnessCheck (256*214+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part215 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*215+64*i.val+j.val < 104730 →
      witnessCheck (256*215+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part216 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*216+64*i.val+j.val < 104730 →
      witnessCheck (256*216+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part217 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*217+64*i.val+j.val < 104730 →
      witnessCheck (256*217+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part218 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*218+64*i.val+j.val < 104730 →
      witnessCheck (256*218+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part219 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*219+64*i.val+j.val < 104730 →
      witnessCheck (256*219+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part220 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*220+64*i.val+j.val < 104730 →
      witnessCheck (256*220+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part221 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*221+64*i.val+j.val < 104730 →
      witnessCheck (256*221+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part222 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*222+64*i.val+j.val < 104730 →
      witnessCheck (256*222+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part223 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*223+64*i.val+j.val < 104730 →
      witnessCheck (256*223+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part224 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*224+64*i.val+j.val < 104730 →
      witnessCheck (256*224+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part225 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*225+64*i.val+j.val < 104730 →
      witnessCheck (256*225+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part226 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*226+64*i.val+j.val < 104730 →
      witnessCheck (256*226+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part227 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*227+64*i.val+j.val < 104730 →
      witnessCheck (256*227+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part228 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*228+64*i.val+j.val < 104730 →
      witnessCheck (256*228+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part229 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*229+64*i.val+j.val < 104730 →
      witnessCheck (256*229+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part230 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*230+64*i.val+j.val < 104730 →
      witnessCheck (256*230+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part231 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*231+64*i.val+j.val < 104730 →
      witnessCheck (256*231+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part232 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*232+64*i.val+j.val < 104730 →
      witnessCheck (256*232+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part233 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*233+64*i.val+j.val < 104730 →
      witnessCheck (256*233+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part234 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*234+64*i.val+j.val < 104730 →
      witnessCheck (256*234+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part235 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*235+64*i.val+j.val < 104730 →
      witnessCheck (256*235+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part236 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*236+64*i.val+j.val < 104730 →
      witnessCheck (256*236+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part237 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*237+64*i.val+j.val < 104730 →
      witnessCheck (256*237+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part238 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*238+64*i.val+j.val < 104730 →
      witnessCheck (256*238+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part239 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*239+64*i.val+j.val < 104730 →
      witnessCheck (256*239+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part240 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*240+64*i.val+j.val < 104730 →
      witnessCheck (256*240+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part241 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*241+64*i.val+j.val < 104730 →
      witnessCheck (256*241+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part242 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*242+64*i.val+j.val < 104730 →
      witnessCheck (256*242+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part243 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*243+64*i.val+j.val < 104730 →
      witnessCheck (256*243+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part244 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*244+64*i.val+j.val < 104730 →
      witnessCheck (256*244+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part245 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*245+64*i.val+j.val < 104730 →
      witnessCheck (256*245+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part246 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*246+64*i.val+j.val < 104730 →
      witnessCheck (256*246+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part247 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*247+64*i.val+j.val < 104730 →
      witnessCheck (256*247+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part248 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*248+64*i.val+j.val < 104730 →
      witnessCheck (256*248+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part249 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*249+64*i.val+j.val < 104730 →
      witnessCheck (256*249+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part250 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*250+64*i.val+j.val < 104730 →
      witnessCheck (256*250+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part251 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*251+64*i.val+j.val < 104730 →
      witnessCheck (256*251+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part252 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*252+64*i.val+j.val < 104730 →
      witnessCheck (256*252+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part253 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*253+64*i.val+j.val < 104730 →
      witnessCheck (256*253+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part254 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*254+64*i.val+j.val < 104730 →
      witnessCheck (256*254+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part255 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*255+64*i.val+j.val < 104730 →
      witnessCheck (256*255+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part256 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*256+64*i.val+j.val < 104730 →
      witnessCheck (256*256+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part257 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*257+64*i.val+j.val < 104730 →
      witnessCheck (256*257+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part258 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*258+64*i.val+j.val < 104730 →
      witnessCheck (256*258+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part259 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*259+64*i.val+j.val < 104730 →
      witnessCheck (256*259+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part260 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*260+64*i.val+j.val < 104730 →
      witnessCheck (256*260+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part261 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*261+64*i.val+j.val < 104730 →
      witnessCheck (256*261+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part262 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*262+64*i.val+j.val < 104730 →
      witnessCheck (256*262+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part263 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*263+64*i.val+j.val < 104730 →
      witnessCheck (256*263+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part264 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*264+64*i.val+j.val < 104730 →
      witnessCheck (256*264+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part265 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*265+64*i.val+j.val < 104730 →
      witnessCheck (256*265+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part266 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*266+64*i.val+j.val < 104730 →
      witnessCheck (256*266+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part267 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*267+64*i.val+j.val < 104730 →
      witnessCheck (256*267+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part268 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*268+64*i.val+j.val < 104730 →
      witnessCheck (256*268+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part269 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*269+64*i.val+j.val < 104730 →
      witnessCheck (256*269+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part270 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*270+64*i.val+j.val < 104730 →
      witnessCheck (256*270+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part271 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*271+64*i.val+j.val < 104730 →
      witnessCheck (256*271+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part272 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*272+64*i.val+j.val < 104730 →
      witnessCheck (256*272+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part273 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*273+64*i.val+j.val < 104730 →
      witnessCheck (256*273+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part274 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*274+64*i.val+j.val < 104730 →
      witnessCheck (256*274+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part275 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*275+64*i.val+j.val < 104730 →
      witnessCheck (256*275+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part276 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*276+64*i.val+j.val < 104730 →
      witnessCheck (256*276+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part277 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*277+64*i.val+j.val < 104730 →
      witnessCheck (256*277+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part278 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*278+64*i.val+j.val < 104730 →
      witnessCheck (256*278+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part279 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*279+64*i.val+j.val < 104730 →
      witnessCheck (256*279+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part280 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*280+64*i.val+j.val < 104730 →
      witnessCheck (256*280+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part281 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*281+64*i.val+j.val < 104730 →
      witnessCheck (256*281+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part282 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*282+64*i.val+j.val < 104730 →
      witnessCheck (256*282+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part283 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*283+64*i.val+j.val < 104730 →
      witnessCheck (256*283+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part284 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*284+64*i.val+j.val < 104730 →
      witnessCheck (256*284+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part285 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*285+64*i.val+j.val < 104730 →
      witnessCheck (256*285+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part286 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*286+64*i.val+j.val < 104730 →
      witnessCheck (256*286+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part287 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*287+64*i.val+j.val < 104730 →
      witnessCheck (256*287+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part288 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*288+64*i.val+j.val < 104730 →
      witnessCheck (256*288+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part289 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*289+64*i.val+j.val < 104730 →
      witnessCheck (256*289+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part290 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*290+64*i.val+j.val < 104730 →
      witnessCheck (256*290+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part291 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*291+64*i.val+j.val < 104730 →
      witnessCheck (256*291+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part292 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*292+64*i.val+j.val < 104730 →
      witnessCheck (256*292+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part293 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*293+64*i.val+j.val < 104730 →
      witnessCheck (256*293+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part294 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*294+64*i.val+j.val < 104730 →
      witnessCheck (256*294+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part295 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*295+64*i.val+j.val < 104730 →
      witnessCheck (256*295+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part296 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*296+64*i.val+j.val < 104730 →
      witnessCheck (256*296+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part297 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*297+64*i.val+j.val < 104730 →
      witnessCheck (256*297+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part298 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*298+64*i.val+j.val < 104730 →
      witnessCheck (256*298+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part299 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*299+64*i.val+j.val < 104730 →
      witnessCheck (256*299+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part300 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*300+64*i.val+j.val < 104730 →
      witnessCheck (256*300+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part301 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*301+64*i.val+j.val < 104730 →
      witnessCheck (256*301+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part302 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*302+64*i.val+j.val < 104730 →
      witnessCheck (256*302+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part303 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*303+64*i.val+j.val < 104730 →
      witnessCheck (256*303+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part304 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*304+64*i.val+j.val < 104730 →
      witnessCheck (256*304+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part305 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*305+64*i.val+j.val < 104730 →
      witnessCheck (256*305+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part306 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*306+64*i.val+j.val < 104730 →
      witnessCheck (256*306+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part307 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*307+64*i.val+j.val < 104730 →
      witnessCheck (256*307+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part308 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*308+64*i.val+j.val < 104730 →
      witnessCheck (256*308+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part309 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*309+64*i.val+j.val < 104730 →
      witnessCheck (256*309+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part310 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*310+64*i.val+j.val < 104730 →
      witnessCheck (256*310+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part311 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*311+64*i.val+j.val < 104730 →
      witnessCheck (256*311+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part312 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*312+64*i.val+j.val < 104730 →
      witnessCheck (256*312+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part313 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*313+64*i.val+j.val < 104730 →
      witnessCheck (256*313+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part314 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*314+64*i.val+j.val < 104730 →
      witnessCheck (256*314+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part315 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*315+64*i.val+j.val < 104730 →
      witnessCheck (256*315+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part316 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*316+64*i.val+j.val < 104730 →
      witnessCheck (256*316+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part317 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*317+64*i.val+j.val < 104730 →
      witnessCheck (256*317+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part318 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*318+64*i.val+j.val < 104730 →
      witnessCheck (256*318+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part319 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*319+64*i.val+j.val < 104730 →
      witnessCheck (256*319+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part320 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*320+64*i.val+j.val < 104730 →
      witnessCheck (256*320+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part321 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*321+64*i.val+j.val < 104730 →
      witnessCheck (256*321+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part322 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*322+64*i.val+j.val < 104730 →
      witnessCheck (256*322+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part323 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*323+64*i.val+j.val < 104730 →
      witnessCheck (256*323+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part324 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*324+64*i.val+j.val < 104730 →
      witnessCheck (256*324+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part325 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*325+64*i.val+j.val < 104730 →
      witnessCheck (256*325+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part326 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*326+64*i.val+j.val < 104730 →
      witnessCheck (256*326+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part327 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*327+64*i.val+j.val < 104730 →
      witnessCheck (256*327+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part328 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*328+64*i.val+j.val < 104730 →
      witnessCheck (256*328+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part329 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*329+64*i.val+j.val < 104730 →
      witnessCheck (256*329+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part330 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*330+64*i.val+j.val < 104730 →
      witnessCheck (256*330+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part331 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*331+64*i.val+j.val < 104730 →
      witnessCheck (256*331+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part332 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*332+64*i.val+j.val < 104730 →
      witnessCheck (256*332+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part333 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*333+64*i.val+j.val < 104730 →
      witnessCheck (256*333+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part334 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*334+64*i.val+j.val < 104730 →
      witnessCheck (256*334+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part335 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*335+64*i.val+j.val < 104730 →
      witnessCheck (256*335+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part336 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*336+64*i.val+j.val < 104730 →
      witnessCheck (256*336+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part337 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*337+64*i.val+j.val < 104730 →
      witnessCheck (256*337+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part338 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*338+64*i.val+j.val < 104730 →
      witnessCheck (256*338+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part339 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*339+64*i.val+j.val < 104730 →
      witnessCheck (256*339+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part340 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*340+64*i.val+j.val < 104730 →
      witnessCheck (256*340+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part341 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*341+64*i.val+j.val < 104730 →
      witnessCheck (256*341+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part342 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*342+64*i.val+j.val < 104730 →
      witnessCheck (256*342+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part343 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*343+64*i.val+j.val < 104730 →
      witnessCheck (256*343+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part344 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*344+64*i.val+j.val < 104730 →
      witnessCheck (256*344+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part345 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*345+64*i.val+j.val < 104730 →
      witnessCheck (256*345+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part346 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*346+64*i.val+j.val < 104730 →
      witnessCheck (256*346+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part347 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*347+64*i.val+j.val < 104730 →
      witnessCheck (256*347+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part348 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*348+64*i.val+j.val < 104730 →
      witnessCheck (256*348+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part349 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*349+64*i.val+j.val < 104730 →
      witnessCheck (256*349+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part350 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*350+64*i.val+j.val < 104730 →
      witnessCheck (256*350+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part351 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*351+64*i.val+j.val < 104730 →
      witnessCheck (256*351+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part352 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*352+64*i.val+j.val < 104730 →
      witnessCheck (256*352+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part353 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*353+64*i.val+j.val < 104730 →
      witnessCheck (256*353+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part354 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*354+64*i.val+j.val < 104730 →
      witnessCheck (256*354+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part355 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*355+64*i.val+j.val < 104730 →
      witnessCheck (256*355+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part356 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*356+64*i.val+j.val < 104730 →
      witnessCheck (256*356+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part357 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*357+64*i.val+j.val < 104730 →
      witnessCheck (256*357+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part358 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*358+64*i.val+j.val < 104730 →
      witnessCheck (256*358+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part359 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*359+64*i.val+j.val < 104730 →
      witnessCheck (256*359+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part360 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*360+64*i.val+j.val < 104730 →
      witnessCheck (256*360+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part361 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*361+64*i.val+j.val < 104730 →
      witnessCheck (256*361+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part362 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*362+64*i.val+j.val < 104730 →
      witnessCheck (256*362+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part363 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*363+64*i.val+j.val < 104730 →
      witnessCheck (256*363+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part364 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*364+64*i.val+j.val < 104730 →
      witnessCheck (256*364+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part365 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*365+64*i.val+j.val < 104730 →
      witnessCheck (256*365+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part366 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*366+64*i.val+j.val < 104730 →
      witnessCheck (256*366+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part367 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*367+64*i.val+j.val < 104730 →
      witnessCheck (256*367+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part368 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*368+64*i.val+j.val < 104730 →
      witnessCheck (256*368+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part369 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*369+64*i.val+j.val < 104730 →
      witnessCheck (256*369+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part370 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*370+64*i.val+j.val < 104730 →
      witnessCheck (256*370+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part371 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*371+64*i.val+j.val < 104730 →
      witnessCheck (256*371+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part372 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*372+64*i.val+j.val < 104730 →
      witnessCheck (256*372+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part373 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*373+64*i.val+j.val < 104730 →
      witnessCheck (256*373+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part374 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*374+64*i.val+j.val < 104730 →
      witnessCheck (256*374+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part375 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*375+64*i.val+j.val < 104730 →
      witnessCheck (256*375+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part376 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*376+64*i.val+j.val < 104730 →
      witnessCheck (256*376+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part377 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*377+64*i.val+j.val < 104730 →
      witnessCheck (256*377+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part378 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*378+64*i.val+j.val < 104730 →
      witnessCheck (256*378+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part379 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*379+64*i.val+j.val < 104730 →
      witnessCheck (256*379+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part380 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*380+64*i.val+j.val < 104730 →
      witnessCheck (256*380+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part381 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*381+64*i.val+j.val < 104730 →
      witnessCheck (256*381+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part382 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*382+64*i.val+j.val < 104730 →
      witnessCheck (256*382+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part383 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*383+64*i.val+j.val < 104730 →
      witnessCheck (256*383+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part384 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*384+64*i.val+j.val < 104730 →
      witnessCheck (256*384+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part385 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*385+64*i.val+j.val < 104730 →
      witnessCheck (256*385+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part386 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*386+64*i.val+j.val < 104730 →
      witnessCheck (256*386+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part387 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*387+64*i.val+j.val < 104730 →
      witnessCheck (256*387+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part388 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*388+64*i.val+j.val < 104730 →
      witnessCheck (256*388+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part389 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*389+64*i.val+j.val < 104730 →
      witnessCheck (256*389+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part390 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*390+64*i.val+j.val < 104730 →
      witnessCheck (256*390+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part391 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*391+64*i.val+j.val < 104730 →
      witnessCheck (256*391+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part392 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*392+64*i.val+j.val < 104730 →
      witnessCheck (256*392+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part393 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*393+64*i.val+j.val < 104730 →
      witnessCheck (256*393+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part394 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*394+64*i.val+j.val < 104730 →
      witnessCheck (256*394+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part395 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*395+64*i.val+j.val < 104730 →
      witnessCheck (256*395+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part396 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*396+64*i.val+j.val < 104730 →
      witnessCheck (256*396+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part397 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*397+64*i.val+j.val < 104730 →
      witnessCheck (256*397+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part398 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*398+64*i.val+j.val < 104730 →
      witnessCheck (256*398+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part399 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*399+64*i.val+j.val < 104730 →
      witnessCheck (256*399+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part400 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*400+64*i.val+j.val < 104730 →
      witnessCheck (256*400+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part401 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*401+64*i.val+j.val < 104730 →
      witnessCheck (256*401+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part402 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*402+64*i.val+j.val < 104730 →
      witnessCheck (256*402+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part403 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*403+64*i.val+j.val < 104730 →
      witnessCheck (256*403+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part404 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*404+64*i.val+j.val < 104730 →
      witnessCheck (256*404+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part405 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*405+64*i.val+j.val < 104730 →
      witnessCheck (256*405+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part406 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*406+64*i.val+j.val < 104730 →
      witnessCheck (256*406+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part407 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*407+64*i.val+j.val < 104730 →
      witnessCheck (256*407+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part408 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*408+64*i.val+j.val < 104730 →
      witnessCheck (256*408+64*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem witness_part409 : ∀ i : Fin 4, ∀ j : Fin 64,
    256*409+64*i.val+j.val < 104730 →
      witnessCheck (256*409+64*i.val+j.val) = true := by
  decide +kernel

theorem witness_parts (q : Fin 410) : ∀ i : Fin 4, ∀ j : Fin 64,
    256*q.val+64*i.val+j.val < 104730 →
      witnessCheck (256*q.val+64*i.val+j.val) = true := by
  fin_cases q
  · exact witness_part0
  · exact witness_part1
  · exact witness_part2
  · exact witness_part3
  · exact witness_part4
  · exact witness_part5
  · exact witness_part6
  · exact witness_part7
  · exact witness_part8
  · exact witness_part9
  · exact witness_part10
  · exact witness_part11
  · exact witness_part12
  · exact witness_part13
  · exact witness_part14
  · exact witness_part15
  · exact witness_part16
  · exact witness_part17
  · exact witness_part18
  · exact witness_part19
  · exact witness_part20
  · exact witness_part21
  · exact witness_part22
  · exact witness_part23
  · exact witness_part24
  · exact witness_part25
  · exact witness_part26
  · exact witness_part27
  · exact witness_part28
  · exact witness_part29
  · exact witness_part30
  · exact witness_part31
  · exact witness_part32
  · exact witness_part33
  · exact witness_part34
  · exact witness_part35
  · exact witness_part36
  · exact witness_part37
  · exact witness_part38
  · exact witness_part39
  · exact witness_part40
  · exact witness_part41
  · exact witness_part42
  · exact witness_part43
  · exact witness_part44
  · exact witness_part45
  · exact witness_part46
  · exact witness_part47
  · exact witness_part48
  · exact witness_part49
  · exact witness_part50
  · exact witness_part51
  · exact witness_part52
  · exact witness_part53
  · exact witness_part54
  · exact witness_part55
  · exact witness_part56
  · exact witness_part57
  · exact witness_part58
  · exact witness_part59
  · exact witness_part60
  · exact witness_part61
  · exact witness_part62
  · exact witness_part63
  · exact witness_part64
  · exact witness_part65
  · exact witness_part66
  · exact witness_part67
  · exact witness_part68
  · exact witness_part69
  · exact witness_part70
  · exact witness_part71
  · exact witness_part72
  · exact witness_part73
  · exact witness_part74
  · exact witness_part75
  · exact witness_part76
  · exact witness_part77
  · exact witness_part78
  · exact witness_part79
  · exact witness_part80
  · exact witness_part81
  · exact witness_part82
  · exact witness_part83
  · exact witness_part84
  · exact witness_part85
  · exact witness_part86
  · exact witness_part87
  · exact witness_part88
  · exact witness_part89
  · exact witness_part90
  · exact witness_part91
  · exact witness_part92
  · exact witness_part93
  · exact witness_part94
  · exact witness_part95
  · exact witness_part96
  · exact witness_part97
  · exact witness_part98
  · exact witness_part99
  · exact witness_part100
  · exact witness_part101
  · exact witness_part102
  · exact witness_part103
  · exact witness_part104
  · exact witness_part105
  · exact witness_part106
  · exact witness_part107
  · exact witness_part108
  · exact witness_part109
  · exact witness_part110
  · exact witness_part111
  · exact witness_part112
  · exact witness_part113
  · exact witness_part114
  · exact witness_part115
  · exact witness_part116
  · exact witness_part117
  · exact witness_part118
  · exact witness_part119
  · exact witness_part120
  · exact witness_part121
  · exact witness_part122
  · exact witness_part123
  · exact witness_part124
  · exact witness_part125
  · exact witness_part126
  · exact witness_part127
  · exact witness_part128
  · exact witness_part129
  · exact witness_part130
  · exact witness_part131
  · exact witness_part132
  · exact witness_part133
  · exact witness_part134
  · exact witness_part135
  · exact witness_part136
  · exact witness_part137
  · exact witness_part138
  · exact witness_part139
  · exact witness_part140
  · exact witness_part141
  · exact witness_part142
  · exact witness_part143
  · exact witness_part144
  · exact witness_part145
  · exact witness_part146
  · exact witness_part147
  · exact witness_part148
  · exact witness_part149
  · exact witness_part150
  · exact witness_part151
  · exact witness_part152
  · exact witness_part153
  · exact witness_part154
  · exact witness_part155
  · exact witness_part156
  · exact witness_part157
  · exact witness_part158
  · exact witness_part159
  · exact witness_part160
  · exact witness_part161
  · exact witness_part162
  · exact witness_part163
  · exact witness_part164
  · exact witness_part165
  · exact witness_part166
  · exact witness_part167
  · exact witness_part168
  · exact witness_part169
  · exact witness_part170
  · exact witness_part171
  · exact witness_part172
  · exact witness_part173
  · exact witness_part174
  · exact witness_part175
  · exact witness_part176
  · exact witness_part177
  · exact witness_part178
  · exact witness_part179
  · exact witness_part180
  · exact witness_part181
  · exact witness_part182
  · exact witness_part183
  · exact witness_part184
  · exact witness_part185
  · exact witness_part186
  · exact witness_part187
  · exact witness_part188
  · exact witness_part189
  · exact witness_part190
  · exact witness_part191
  · exact witness_part192
  · exact witness_part193
  · exact witness_part194
  · exact witness_part195
  · exact witness_part196
  · exact witness_part197
  · exact witness_part198
  · exact witness_part199
  · exact witness_part200
  · exact witness_part201
  · exact witness_part202
  · exact witness_part203
  · exact witness_part204
  · exact witness_part205
  · exact witness_part206
  · exact witness_part207
  · exact witness_part208
  · exact witness_part209
  · exact witness_part210
  · exact witness_part211
  · exact witness_part212
  · exact witness_part213
  · exact witness_part214
  · exact witness_part215
  · exact witness_part216
  · exact witness_part217
  · exact witness_part218
  · exact witness_part219
  · exact witness_part220
  · exact witness_part221
  · exact witness_part222
  · exact witness_part223
  · exact witness_part224
  · exact witness_part225
  · exact witness_part226
  · exact witness_part227
  · exact witness_part228
  · exact witness_part229
  · exact witness_part230
  · exact witness_part231
  · exact witness_part232
  · exact witness_part233
  · exact witness_part234
  · exact witness_part235
  · exact witness_part236
  · exact witness_part237
  · exact witness_part238
  · exact witness_part239
  · exact witness_part240
  · exact witness_part241
  · exact witness_part242
  · exact witness_part243
  · exact witness_part244
  · exact witness_part245
  · exact witness_part246
  · exact witness_part247
  · exact witness_part248
  · exact witness_part249
  · exact witness_part250
  · exact witness_part251
  · exact witness_part252
  · exact witness_part253
  · exact witness_part254
  · exact witness_part255
  · exact witness_part256
  · exact witness_part257
  · exact witness_part258
  · exact witness_part259
  · exact witness_part260
  · exact witness_part261
  · exact witness_part262
  · exact witness_part263
  · exact witness_part264
  · exact witness_part265
  · exact witness_part266
  · exact witness_part267
  · exact witness_part268
  · exact witness_part269
  · exact witness_part270
  · exact witness_part271
  · exact witness_part272
  · exact witness_part273
  · exact witness_part274
  · exact witness_part275
  · exact witness_part276
  · exact witness_part277
  · exact witness_part278
  · exact witness_part279
  · exact witness_part280
  · exact witness_part281
  · exact witness_part282
  · exact witness_part283
  · exact witness_part284
  · exact witness_part285
  · exact witness_part286
  · exact witness_part287
  · exact witness_part288
  · exact witness_part289
  · exact witness_part290
  · exact witness_part291
  · exact witness_part292
  · exact witness_part293
  · exact witness_part294
  · exact witness_part295
  · exact witness_part296
  · exact witness_part297
  · exact witness_part298
  · exact witness_part299
  · exact witness_part300
  · exact witness_part301
  · exact witness_part302
  · exact witness_part303
  · exact witness_part304
  · exact witness_part305
  · exact witness_part306
  · exact witness_part307
  · exact witness_part308
  · exact witness_part309
  · exact witness_part310
  · exact witness_part311
  · exact witness_part312
  · exact witness_part313
  · exact witness_part314
  · exact witness_part315
  · exact witness_part316
  · exact witness_part317
  · exact witness_part318
  · exact witness_part319
  · exact witness_part320
  · exact witness_part321
  · exact witness_part322
  · exact witness_part323
  · exact witness_part324
  · exact witness_part325
  · exact witness_part326
  · exact witness_part327
  · exact witness_part328
  · exact witness_part329
  · exact witness_part330
  · exact witness_part331
  · exact witness_part332
  · exact witness_part333
  · exact witness_part334
  · exact witness_part335
  · exact witness_part336
  · exact witness_part337
  · exact witness_part338
  · exact witness_part339
  · exact witness_part340
  · exact witness_part341
  · exact witness_part342
  · exact witness_part343
  · exact witness_part344
  · exact witness_part345
  · exact witness_part346
  · exact witness_part347
  · exact witness_part348
  · exact witness_part349
  · exact witness_part350
  · exact witness_part351
  · exact witness_part352
  · exact witness_part353
  · exact witness_part354
  · exact witness_part355
  · exact witness_part356
  · exact witness_part357
  · exact witness_part358
  · exact witness_part359
  · exact witness_part360
  · exact witness_part361
  · exact witness_part362
  · exact witness_part363
  · exact witness_part364
  · exact witness_part365
  · exact witness_part366
  · exact witness_part367
  · exact witness_part368
  · exact witness_part369
  · exact witness_part370
  · exact witness_part371
  · exact witness_part372
  · exact witness_part373
  · exact witness_part374
  · exact witness_part375
  · exact witness_part376
  · exact witness_part377
  · exact witness_part378
  · exact witness_part379
  · exact witness_part380
  · exact witness_part381
  · exact witness_part382
  · exact witness_part383
  · exact witness_part384
  · exact witness_part385
  · exact witness_part386
  · exact witness_part387
  · exact witness_part388
  · exact witness_part389
  · exact witness_part390
  · exact witness_part391
  · exact witness_part392
  · exact witness_part393
  · exact witness_part394
  · exact witness_part395
  · exact witness_part396
  · exact witness_part397
  · exact witness_part398
  · exact witness_part399
  · exact witness_part400
  · exact witness_part401
  · exact witness_part402
  · exact witness_part403
  · exact witness_part404
  · exact witness_part405
  · exact witness_part406
  · exact witness_part407
  · exact witness_part408
  · exact witness_part409

theorem witnessCheck_all (n : ℕ) (hn : n < 104730) : witnessCheck n = true := by
  have h := witness_parts ⟨n/256, by omega⟩
    ⟨(n%256)/64, by omega⟩ ⟨n%64, by omega⟩
  have he : 256*(n/256)+64*((n%256)/64)+n%64=n := by omega
  rw [he] at h
  exact h (by omega)

/-- Every prime in the requested range has an explicit bounded rotation witness. -/
theorem prime_has_rotation (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hpmax : p ≤ 104729) :
    ∃ b, 1 < b ∧ b < p ∧ 0 < p/b ∧ p/b < b ∧ p%b < b ∧
      (p/b ≠ 1 ∨ p%b ≠ 1) ∧ (p%b*b+p/b).Prime := by
  have hpt : primeTest p = true := (primeTest_iff p (by omega)).2 hp
  have hc := witnessCheck_all p (by omega)
  unfold witnessCheck at hc
  rw [if_pos hp5, hpt] at hc
  simp only [if_true, Bool.and_eq_true] at hc
  rcases hc with ⟨hbBool, hqtest⟩
  have hb := of_decide_eq_true hbBool
  let b := Nat.sqrt p + 1 + codeAt p
  let h := p / b
  let l := p % b
  let q := l*b+h
  rcases hb with ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  have hqbound : q ≤ 104976 := by
    have hh : q ≤ 104729 := by simpa [q,h,l] using hb7
    omega
  have hprimeq : q.Prime := (primeTest_iff q hqbound).mp hqtest
  exact ⟨b, hb1, hb2, hb3, hb4, hb5, hb6, by simpa [q,h,l,b] using hprimeq⟩

end A328040Arithmetic

namespace CircularPrimeRange

open OMA.S_oeis_a328040

/-- In a two-digit expansion, rotation exchanges the low and high digits. -/
theorem good_of_two_digits {b p : ℕ} (hp : p.Prime) (hb : 1 < b)
    (hpos : 0 < p / b) (hhigh : p / b < b)
    (hn : p / b ≠ 1 ∨ p % b ≠ 1) (hrot : (p % b * b + p / b).Prime) :
    IsGood b p := by
  let x := p % b
  let y := p / b
  have hx : x < b := Nat.mod_lt _ (by omega)
  have hy : y ≠ 0 := Nat.ne_of_gt hpos
  have hxy : x + b*y = p := Nat.mod_add_div _ _
  have hd : Nat.digits b p = [x,y] := by
    calc
      Nat.digits b p = Nat.digits b (x+b*y) := congrArg (Nat.digits b) hxy.symm
      _ = [x,y] := by rw [Nat.digits_add _ hb _ _ hx (Or.inr hy), Nat.digits_of_lt _ _ hy hhigh]
  unfold IsGood
  rw [hd]
  refine ⟨by simp, ?_, ?_⟩
  · intro h
    exact hn.elim (fun hy => hy (h y (by simp))) (fun hx => hx (h x (by simp)))
  · intro i hi
    have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    rcases hi' with rfl | rfl
    · change (x + b * (y + b*0)).Prime
      simpa [hxy] using hp
    · change (y + b * (x + b*0)).Prime
      simpa [x,y,mul_comm,add_comm] using hrot

theorem range_of_certificate
    (rank : 10000 ≤ Nat.count Nat.Prime 104730)
    (witnesses : ∀ p : ℕ, 5 ≤ p → p ≤ 104729 → p.Prime →
      ∃ b : ℕ, 1 < b ∧ b < p ∧ 0 < p / b ∧ p / b < b ∧
        (p / b ≠ 1 ∨ p % b ≠ 1) ∧ (p % b * b + p / b).Prime) :
    OMA.R_oeis_a328040_R1.H1 := by
  intro n hn hn'
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have hmin : 5 ≤ p := Nat.nth_prime_two_eq_five ▸
    (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (show 2 ≤ n-1 by omega)
  have hmax : p ≤ 104729 := by
    have bound : n-1 < Nat.count Nat.Prime 104730 := by omega
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count bound)
  obtain ⟨b, hb, hbp, hlo, hhi, hnr, hrot⟩ := witnesses p hmin hmax hp
  classical
  apply Finset.card_pos.mpr
  exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hbp⟩,
    good_of_two_digits hp hb hlo hhi hnr hrot⟩⟩

end CircularPrimeRange

theorem OMA.solution : OMA.R_oeis_a328040_R1.H1 := by
  apply CircularPrimeRange.range_of_certificate A328040Arithmetic.prime_count_at_least_10000
  intro p hlo hhi hp
  obtain ⟨b, hb, hbp, hpos, hhigh, _, hnon, hrot⟩ :=
    A328040Arithmetic.prime_has_rotation p hp hlo hhi
  exact ⟨b, hb, hbp, hpos, hhigh, hnon, hrot⟩
