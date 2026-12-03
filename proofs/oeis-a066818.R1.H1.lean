import OMAReductions.R_oeis_a066818_R1

/-!
# Prime sums from prefixes of the Sophie Germain primes

Joseph L. Pe introduced OEIS A066818 in 2002. @jarrettbranch contributed the
registered statement. @goldjoshua81-dev split off the range 1 through 2,000
and reported numerical tests through 100,000. @perturbedmuffin also described
a finite certification approach in team note 674136. @follperson with OpenAI
Codex contributed the kernel-checked certificates and results below.

For every n from 1 through 2,000, some prefix of at most 51 Sophie Germain
primes has prime sum after adding n. At n = 1,063 the least length is 51.
For the original unbounded question, the proportion of inputs with a
positive witness of length at most K is at most 28 K / log N on every
interval of length N ≥ 2. Thus every sublogarithmic length bound succeeds
on a vanishing proportion, uniformly in the interval origin. The proof is
a formalization of a classical upper-bound sieve using Möbius orthogonality
and elementary harmonic estimates. For background see Kevin Ford's Sieve
Methods lecture notes, chapter 4 (https://ford126.web.illinois.edu/sieve2023.pdf).
Even eventual unrestricted success would imply infinitely many Sophie
Germain primes. The unrestricted existence question remains open.
Source: https://oeis.org/A066818
-/
namespace SophieFinite
open Finset OMA.S_oeis_a066818

def sgValues : List ℕ := [2,3,5,11,23,29,41,53,83,89,113,131,173,179,191,233,239,251,281,293,359,419,431,443,491,509,593,641,653,659,683,719,743,761,809,911,953,1013,1019,1031,1049,1103,1223,1229,1289,1409,1439,1451,1481,1499,1511]

def prefixValues : List ℕ := [0,2,5,10,21,44,73,114,167,250,339,452,583,756,935,1126,1359,1598,1849,2130,2423,2782,3201,3632,4075,4566,5075,5668,6309,6962,7621,8304,9023,9766,10527,11336,12247,13200,14213,15232,16263,17312,18415,19638,20867,22156,23565,25004,26455,27936,29435,30946]

/-- Six bits per witness, with the witness for n=1 in the least significant bits. -/
def witnessData : ℕ := 0x28708110108308110308320140309319d10110708510120308510b20321130510918518510d5012810b108528340318b60528d20110108d08718320318b4af20718710111508518128308d18128308b309103305b8110708728910318118108708140108308128308318110309530d10310949710120f08b1095032051852092011850ad48528120708518b2832171014190971851031811a708d18728310918158108d08110308338118308f78b10310720710928718110b08738118308720128309520110308f20510128908b10f283201101087085183103185401219085109103301a0108f08128308318b30338918510510718710f50718160108708118308320128308918510310720d10f28730b10120708b30950318118508918148108d08528120308110108308b10110308118508319110310718558110708110508361130128f08118508330b10120708578110308110b08320118308918518310d20110508d18510141b08d30570338d1012870853091032051812070872811030811810830811810830974031031811050873911031091813050872011010890812830832051013870a510110308110108308118308318518311318510110d08511120318130509f21730310918528520d1811090871874012870871812030931012830851a110318b30910720d48f10738518b38720b28528d18128508920128108708740350318b10120908110108308118308330118108708510110308110108308b10310322330510920510110d08570f40318118508920b28310950118508918110108f08d58128308b10120308110908318518310920140908d20510140708518128309710138308748510330170b08718740110908518b20320110108f08718310319d30520720d10911318130f08720118308720118308920510150d08710128308b10128308118108308128308318518310d3051091093811050b320128108708d30338318110108d08510310330118b0896011010890851832831811010870af10110308160508348b10310d18149108d18110308d20728128708510140308b10128308128908319118310738528110708510128308d18128308140508320b30110708540910318110b08938d18110708118508330710320718528f11331710120708118108308118308330718310d18510110908110108308130308318b30310930510111508510b20348130108708140108308518328318110108708d10310330760140709110910318118508918528310d20740120708110508320b48129308118508318110308720548110708110b08338110308960118308920b10120708510b20330110f08938b18110708529b20320110908f18528110908b30128308110908318590310918128108708d10158308518120308110108308b3031032011890873911031071816010870811030832011830931811010870ab10120308510120308b10910320118508918118108d08548120308510138308d10510318118508d18128308d18548340718510520948110108708b18338322530120708510110308118b08321118110708118908320510120d08728f10318b10120708148108308170308318718110d08510110308110508320118108708b40310320110108d08510310330118508920b1011090811890831851013870a340110308110508338118308918130308d18b10120f08510140308110108308d40310318128f08d48110308718528320750710128908110108308128308318b30310718510112b08511550320118108d08118308330128108708510110308b1012030931011030871a110318118108708528110308130108308110308320d3031091811050ab18710320718118108708110108308518320320110108f08d10110308518120308110908318118308918128109508710320318110108908d10110308118508318510310720540110708110108308118108308118308318b10110708510110308110f08320128108708118308320110108d08510110308b101203081101083081183083181181087085101103081101083081101083081301081

def witness (n : ℕ) : ℕ := (witnessData >>> (6*(n-1))) % 64

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_0 : ∀ n : Fin 63,
    ((63*0+n.val).Prime ∧ (2*(63*0+n.val)+1).Prime) ↔
      63*0+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_1 : ∀ n : Fin 63,
    ((63*1+n.val).Prime ∧ (2*(63*1+n.val)+1).Prime) ↔
      63*1+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_2 : ∀ n : Fin 63,
    ((63*2+n.val).Prime ∧ (2*(63*2+n.val)+1).Prime) ↔
      63*2+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_3 : ∀ n : Fin 63,
    ((63*3+n.val).Prime ∧ (2*(63*3+n.val)+1).Prime) ↔
      63*3+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_4 : ∀ n : Fin 63,
    ((63*4+n.val).Prime ∧ (2*(63*4+n.val)+1).Prime) ↔
      63*4+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_5 : ∀ n : Fin 63,
    ((63*5+n.val).Prime ∧ (2*(63*5+n.val)+1).Prime) ↔
      63*5+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_6 : ∀ n : Fin 63,
    ((63*6+n.val).Prime ∧ (2*(63*6+n.val)+1).Prime) ↔
      63*6+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_7 : ∀ n : Fin 63,
    ((63*7+n.val).Prime ∧ (2*(63*7+n.val)+1).Prime) ↔
      63*7+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_8 : ∀ n : Fin 63,
    ((63*8+n.val).Prime ∧ (2*(63*8+n.val)+1).Prime) ↔
      63*8+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_9 : ∀ n : Fin 63,
    ((63*9+n.val).Prime ∧ (2*(63*9+n.val)+1).Prime) ↔
      63*9+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_10 : ∀ n : Fin 63,
    ((63*10+n.val).Prime ∧ (2*(63*10+n.val)+1).Prime) ↔
      63*10+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_11 : ∀ n : Fin 63,
    ((63*11+n.val).Prime ∧ (2*(63*11+n.val)+1).Prime) ↔
      63*11+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_12 : ∀ n : Fin 63,
    ((63*12+n.val).Prime ∧ (2*(63*12+n.val)+1).Prime) ↔
      63*12+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_13 : ∀ n : Fin 63,
    ((63*13+n.val).Prime ∧ (2*(63*13+n.val)+1).Prime) ↔
      63*13+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_14 : ∀ n : Fin 63,
    ((63*14+n.val).Prime ∧ (2*(63*14+n.val)+1).Prime) ↔
      63*14+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_15 : ∀ n : Fin 63,
    ((63*15+n.val).Prime ∧ (2*(63*15+n.val)+1).Prime) ↔
      63*15+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_16 : ∀ n : Fin 63,
    ((63*16+n.val).Prime ∧ (2*(63*16+n.val)+1).Prime) ↔
      63*16+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_17 : ∀ n : Fin 63,
    ((63*17+n.val).Prime ∧ (2*(63*17+n.val)+1).Prime) ↔
      63*17+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_18 : ∀ n : Fin 63,
    ((63*18+n.val).Prime ∧ (2*(63*18+n.val)+1).Prime) ↔
      63*18+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_19 : ∀ n : Fin 63,
    ((63*19+n.val).Prime ∧ (2*(63*19+n.val)+1).Prime) ↔
      63*19+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_20 : ∀ n : Fin 63,
    ((63*20+n.val).Prime ∧ (2*(63*20+n.val)+1).Prime) ↔
      63*20+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_21 : ∀ n : Fin 63,
    ((63*21+n.val).Prime ∧ (2*(63*21+n.val)+1).Prime) ↔
      63*21+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_22 : ∀ n : Fin 63,
    ((63*22+n.val).Prime ∧ (2*(63*22+n.val)+1).Prime) ↔
      63*22+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private lemma sg_census_23 : ∀ n : Fin 63,
    ((63*23+n.val).Prime ∧ (2*(63*23+n.val)+1).Prime) ↔
      63*23+n.val∈sgValues := by
  intro n
  fin_cases n <;> norm_num [sgValues]

lemma sg_census (n : Fin 1512) :
    (n.val.Prime ∧ (2*n.val+1).Prime) ↔ n.val∈sgValues := by
  have he : 63*(n.val/63)+n.val%63=n.val := by omega
  have h : ∀ b : Fin 24, ∀ i : Fin 63,
      ((63*b.val+i.val).Prime ∧ (2*(63*b.val+i.val)+1).Prime) ↔
        63*b.val+i.val∈sgValues := by
    intro b
    fin_cases b
    · exact sg_census_0
    · exact sg_census_1
    · exact sg_census_2
    · exact sg_census_3
    · exact sg_census_4
    · exact sg_census_5
    · exact sg_census_6
    · exact sg_census_7
    · exact sg_census_8
    · exact sg_census_9
    · exact sg_census_10
    · exact sg_census_11
    · exact sg_census_12
    · exact sg_census_13
    · exact sg_census_14
    · exact sg_census_15
    · exact sg_census_16
    · exact sg_census_17
    · exact sg_census_18
    · exact sg_census_19
    · exact sg_census_20
    · exact sg_census_21
    · exact sg_census_22
    · exact sg_census_23
  have hn := h ⟨n.val/63,by omega⟩ ⟨n.val%63,by omega⟩
  simpa only [he] using hn

set_option maxRecDepth 4000 in
lemma sg_layout : ∀ i : Fin 51,
    sgValues[i.val]!<1512 ∧ sgValues[i.val]!∈sgValues ∧
    (sgValues.toFinset.filter (fun p => p<sgValues[i.val]!)).card=i.val := by
  decide +kernel

lemma sg_checked (i : Fin 51) :
    (sgValues[i.val]!).Prime ∧ (2*sgValues[i.val]!+1).Prime ∧
    Nat.count (fun p : ℕ => p.Prime ∧ (2*p+1).Prime) sgValues[i.val]! = i.val := by
  have hi := sg_layout i
  have hp := (sg_census ⟨sgValues[i.val]!,hi.1⟩).mpr hi.2.1
  refine ⟨hp.1,hp.2,?_⟩
  rw [Nat.count_eq_card_filter_range]
  have he : (range sgValues[i.val]!).filter (fun p : ℕ => p.Prime ∧ (2*p+1).Prime) =
      sgValues.toFinset.filter (fun p => p<sgValues[i.val]!) := by
    ext p
    simp only [mem_filter,mem_range,List.mem_toFinset]
    constructor
    · rintro ⟨hbound,hp⟩
      exact ⟨(sg_census ⟨p,by omega⟩).mp hp,hbound⟩
    · rintro ⟨hp,hbound⟩
      exact ⟨hbound,(sg_census ⟨p,by omega⟩).mpr hp⟩
  rw [he]
  exact hi.2.2

lemma sg_eq (i : Fin 51) : sg i.val=sgValues[i.val]! := by
  have hi := sg_checked i
  have h := Nat.nth_count (p := fun p : ℕ => p.Prime ∧ (2*p+1).Prime) ⟨hi.1,hi.2.1⟩
  rw [hi.2.2] at h
  exact h

set_option maxRecDepth 4000 in
lemma prefix_checked : ∀ i : Fin 52,
    prefixValues[i.val]! = ∑ j ∈ range i.val, sgValues[j]! := by
  decide +kernel

lemma prefix_eq {k : ℕ} (hk : k≤51) :
    (∑ j ∈ range k, sg j)=prefixValues[k]! := by
  calc
    _ = ∑ j ∈ range k, sgValues[j]! := by
      apply sum_congr rfl
      intro j hj
      exact sg_eq ⟨j,by have := mem_range.mp hj; omega⟩
    _ = _ := (prefix_checked ⟨k,by omega⟩).symm


end SophieFinite

namespace SophieFinite

def primeValues : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233] ++
  [239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547] ++
  [557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877] ++
  [881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229] ++
  [1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597] ++
  [1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993] ++
  [1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2113,2129,2131,2137,2143,2153,2161,2179,2203,2207,2213,2221,2237,2243,2251,2267,2269,2273,2281,2287,2293,2309,2333,2339,2347,2351,2371,2377,2381,2389,2399,2411,2417,2437] ++
  [2447,2467,2473,2477,2521,2539,2543,2549,2551,2557,2591,2609,2617,2657,2671,2677,2683,2687,2689,2693,2707,2711,2731,2741,2767,2797,2819,2833,2843,2851,2861,2879,2887,2897,2927,2969,2999,3019,3023,3061,3067,3167,3169,3187,3191,3229,3259,3299,3343,3467] ++
  [3491,3529,3541,3559,3617,3659,3673,3697,3733,3767,3851,4051,4093,4111,4261,4373,4423,4519,4523,4637,4691,4783,4801,4813,4871,4987,5023,5081,5107,5437,5443,5479,5647,5741,6011,6271,6361,6373,6763,7187,7477,7561,7823,8101,8941,9173,9391,9697,10009,11119] ++
  [11719,12601,12911,13709,14633,17029,17959,19843,19927,20231,23981,25453,26017,26921,29881,32009]

def primeMask : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000020000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020020000000000000000000000800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000800000000000000000000000000000000000000000800000000820000000000000000000000000000000000000000000000000000000000000000000000000000000000800000200000000000000800000000800000000000000000000000000008000000000000020020000800000000000000000000008000000000000200000000000000000000000000008800000000000000000000000800000000000200000000000000000000000000020000000000000000000000000000000000000800020000000000800000000000000000000000000000000000000000000000008000000000000000000008000000020000000020000020008000000000200000000000000800020020000000008000008000000000000000000000000000000800000000008000000000800000020000000008800028000000000000000000000000820000000008800008000000200000000008000000200808000200808020008000020000000800000200800008800228820800200000000020200008000000020a08800020000000000220800008020000208008020220800008808200000200020820228000808200020208800000800020200820a00020008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28a8

set_option maxRecDepth 4000 in
private lemma prime_chunk_0 : ∀ p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233] : List ℕ), p.Prime := by
  norm_num

set_option maxRecDepth 4000 in
private lemma prime_chunk_1 : ∀ p ∈ ([239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547] : List ℕ), p.Prime := by
  norm_num

set_option maxRecDepth 4000 in
private lemma prime_chunk_2 : ∀ p ∈ ([557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877] : List ℕ), p.Prime := by
  norm_num

set_option maxRecDepth 4000 in
private lemma prime_chunk_3 : ∀ p ∈ ([881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229] : List ℕ), p.Prime := by
  norm_num

set_option maxRecDepth 4000 in
private lemma prime_chunk_4 : ∀ p ∈ ([1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597] : List ℕ), p.Prime := by
  norm_num

set_option maxRecDepth 4000 in
private lemma prime_chunk_5 : ∀ p ∈ ([1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993] : List ℕ), p.Prime := by
  norm_num

set_option maxRecDepth 4000 in
private lemma prime_chunk_6 : ∀ p ∈ ([1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2113,2129,2131,2137,2143,2153,2161,2179,2203,2207,2213,2221,2237,2243,2251,2267,2269,2273,2281,2287,2293,2309,2333,2339,2347,2351,2371,2377,2381,2389,2399,2411,2417,2437] : List ℕ), p.Prime := by
  norm_num

set_option maxRecDepth 4000 in
private lemma prime_chunk_7 : ∀ p ∈ ([2447,2467,2473,2477,2521,2539,2543,2549,2551,2557,2591,2609,2617,2657,2671,2677,2683,2687,2689,2693,2707,2711,2731,2741,2767,2797,2819,2833,2843,2851,2861,2879,2887,2897,2927,2969,2999,3019,3023,3061,3067,3167,3169,3187,3191,3229,3259,3299,3343,3467] : List ℕ), p.Prime := by
  norm_num

set_option maxRecDepth 4000 in
private lemma prime_chunk_8 : ∀ p ∈ ([3491,3529,3541,3559,3617,3659,3673,3697,3733,3767,3851,4051,4093,4111,4261,4373,4423,4519,4523,4637,4691,4783,4801,4813,4871,4987,5023,5081,5107,5437,5443,5479,5647,5741,6011,6271,6361,6373,6763,7187,7477,7561,7823,8101,8941,9173,9391,9697,10009,11119] : List ℕ), p.Prime := by
  norm_num

set_option maxRecDepth 4000 in
private lemma prime_chunk_9 : ∀ p ∈ ([11719,12601,12911,13709,14633,17029,17959,19843,19927,20231,23981,25453,26017,26921,29881,32009] : List ℕ), p.Prime := by
  norm_num

lemma prime_values_prime : ∀ p ∈ primeValues, p.Prime := by
  have merge (s t : List ℕ) (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime) :
      ∀ p ∈ s++t, p.Prime := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hs p hp
    · exact ht p hp
  exact merge _ _ (merge _ _ (merge _ _ (merge _ _ (merge _ _ (merge _ _ (merge _ _ (merge _ _ (merge _ _ (prime_chunk_0) prime_chunk_1) prime_chunk_2) prime_chunk_3) prime_chunk_4) prime_chunk_5) prime_chunk_6) prime_chunk_7) prime_chunk_8) prime_chunk_9

lemma bits_fold (s : List ℕ) (n : ℕ) :
    ((s.foldr (fun p m => (2^p) ||| m) 0).testBit n = true) ↔ n∈s := by
  induction s with
  | nil => simp
  | cons p s ih =>
    by_cases h : p=n
    · subst n
      simp [Nat.testBit_or]
    · simp [Nat.testBit_or,Nat.testBit_two_pow_of_ne h,Ne.symm h,ih]

set_option maxRecDepth 4000 in
lemma primeMask_eq : primeMask=primeValues.foldr (fun p m => (2^p) ||| m) 0 := by
  decide +kernel

lemma primeMask_sound {n : ℕ} (h : primeMask.testBit n=true) : n.Prime := by
  rw [primeMask_eq] at h
  exact prime_values_prime n ((bits_fold _ _).mp h)
end SophieFinite

namespace SophieFinite
open Finset OMA.S_oeis_a066818
set_option maxRecDepth 6000 in
private lemma witness_block_0 : ∀ i : Fin 50,
    0< witness (50*0+i.val+1) ∧ witness (50*0+i.val+1)≤51 ∧
    primeMask.testBit (50*0+i.val+1+prefixValues[witness (50*0+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_1 : ∀ i : Fin 50,
    0< witness (50*1+i.val+1) ∧ witness (50*1+i.val+1)≤51 ∧
    primeMask.testBit (50*1+i.val+1+prefixValues[witness (50*1+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_2 : ∀ i : Fin 50,
    0< witness (50*2+i.val+1) ∧ witness (50*2+i.val+1)≤51 ∧
    primeMask.testBit (50*2+i.val+1+prefixValues[witness (50*2+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_3 : ∀ i : Fin 50,
    0< witness (50*3+i.val+1) ∧ witness (50*3+i.val+1)≤51 ∧
    primeMask.testBit (50*3+i.val+1+prefixValues[witness (50*3+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_4 : ∀ i : Fin 50,
    0< witness (50*4+i.val+1) ∧ witness (50*4+i.val+1)≤51 ∧
    primeMask.testBit (50*4+i.val+1+prefixValues[witness (50*4+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_5 : ∀ i : Fin 50,
    0< witness (50*5+i.val+1) ∧ witness (50*5+i.val+1)≤51 ∧
    primeMask.testBit (50*5+i.val+1+prefixValues[witness (50*5+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_6 : ∀ i : Fin 50,
    0< witness (50*6+i.val+1) ∧ witness (50*6+i.val+1)≤51 ∧
    primeMask.testBit (50*6+i.val+1+prefixValues[witness (50*6+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_7 : ∀ i : Fin 50,
    0< witness (50*7+i.val+1) ∧ witness (50*7+i.val+1)≤51 ∧
    primeMask.testBit (50*7+i.val+1+prefixValues[witness (50*7+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_8 : ∀ i : Fin 50,
    0< witness (50*8+i.val+1) ∧ witness (50*8+i.val+1)≤51 ∧
    primeMask.testBit (50*8+i.val+1+prefixValues[witness (50*8+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_9 : ∀ i : Fin 50,
    0< witness (50*9+i.val+1) ∧ witness (50*9+i.val+1)≤51 ∧
    primeMask.testBit (50*9+i.val+1+prefixValues[witness (50*9+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_10 : ∀ i : Fin 50,
    0< witness (50*10+i.val+1) ∧ witness (50*10+i.val+1)≤51 ∧
    primeMask.testBit (50*10+i.val+1+prefixValues[witness (50*10+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_11 : ∀ i : Fin 50,
    0< witness (50*11+i.val+1) ∧ witness (50*11+i.val+1)≤51 ∧
    primeMask.testBit (50*11+i.val+1+prefixValues[witness (50*11+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_12 : ∀ i : Fin 50,
    0< witness (50*12+i.val+1) ∧ witness (50*12+i.val+1)≤51 ∧
    primeMask.testBit (50*12+i.val+1+prefixValues[witness (50*12+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_13 : ∀ i : Fin 50,
    0< witness (50*13+i.val+1) ∧ witness (50*13+i.val+1)≤51 ∧
    primeMask.testBit (50*13+i.val+1+prefixValues[witness (50*13+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_14 : ∀ i : Fin 50,
    0< witness (50*14+i.val+1) ∧ witness (50*14+i.val+1)≤51 ∧
    primeMask.testBit (50*14+i.val+1+prefixValues[witness (50*14+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_15 : ∀ i : Fin 50,
    0< witness (50*15+i.val+1) ∧ witness (50*15+i.val+1)≤51 ∧
    primeMask.testBit (50*15+i.val+1+prefixValues[witness (50*15+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_16 : ∀ i : Fin 50,
    0< witness (50*16+i.val+1) ∧ witness (50*16+i.val+1)≤51 ∧
    primeMask.testBit (50*16+i.val+1+prefixValues[witness (50*16+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_17 : ∀ i : Fin 50,
    0< witness (50*17+i.val+1) ∧ witness (50*17+i.val+1)≤51 ∧
    primeMask.testBit (50*17+i.val+1+prefixValues[witness (50*17+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_18 : ∀ i : Fin 50,
    0< witness (50*18+i.val+1) ∧ witness (50*18+i.val+1)≤51 ∧
    primeMask.testBit (50*18+i.val+1+prefixValues[witness (50*18+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_19 : ∀ i : Fin 50,
    0< witness (50*19+i.val+1) ∧ witness (50*19+i.val+1)≤51 ∧
    primeMask.testBit (50*19+i.val+1+prefixValues[witness (50*19+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_20 : ∀ i : Fin 50,
    0< witness (50*20+i.val+1) ∧ witness (50*20+i.val+1)≤51 ∧
    primeMask.testBit (50*20+i.val+1+prefixValues[witness (50*20+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_21 : ∀ i : Fin 50,
    0< witness (50*21+i.val+1) ∧ witness (50*21+i.val+1)≤51 ∧
    primeMask.testBit (50*21+i.val+1+prefixValues[witness (50*21+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_22 : ∀ i : Fin 50,
    0< witness (50*22+i.val+1) ∧ witness (50*22+i.val+1)≤51 ∧
    primeMask.testBit (50*22+i.val+1+prefixValues[witness (50*22+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_23 : ∀ i : Fin 50,
    0< witness (50*23+i.val+1) ∧ witness (50*23+i.val+1)≤51 ∧
    primeMask.testBit (50*23+i.val+1+prefixValues[witness (50*23+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_24 : ∀ i : Fin 50,
    0< witness (50*24+i.val+1) ∧ witness (50*24+i.val+1)≤51 ∧
    primeMask.testBit (50*24+i.val+1+prefixValues[witness (50*24+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_25 : ∀ i : Fin 50,
    0< witness (50*25+i.val+1) ∧ witness (50*25+i.val+1)≤51 ∧
    primeMask.testBit (50*25+i.val+1+prefixValues[witness (50*25+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_26 : ∀ i : Fin 50,
    0< witness (50*26+i.val+1) ∧ witness (50*26+i.val+1)≤51 ∧
    primeMask.testBit (50*26+i.val+1+prefixValues[witness (50*26+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_27 : ∀ i : Fin 50,
    0< witness (50*27+i.val+1) ∧ witness (50*27+i.val+1)≤51 ∧
    primeMask.testBit (50*27+i.val+1+prefixValues[witness (50*27+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_28 : ∀ i : Fin 50,
    0< witness (50*28+i.val+1) ∧ witness (50*28+i.val+1)≤51 ∧
    primeMask.testBit (50*28+i.val+1+prefixValues[witness (50*28+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_29 : ∀ i : Fin 50,
    0< witness (50*29+i.val+1) ∧ witness (50*29+i.val+1)≤51 ∧
    primeMask.testBit (50*29+i.val+1+prefixValues[witness (50*29+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_30 : ∀ i : Fin 50,
    0< witness (50*30+i.val+1) ∧ witness (50*30+i.val+1)≤51 ∧
    primeMask.testBit (50*30+i.val+1+prefixValues[witness (50*30+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_31 : ∀ i : Fin 50,
    0< witness (50*31+i.val+1) ∧ witness (50*31+i.val+1)≤51 ∧
    primeMask.testBit (50*31+i.val+1+prefixValues[witness (50*31+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_32 : ∀ i : Fin 50,
    0< witness (50*32+i.val+1) ∧ witness (50*32+i.val+1)≤51 ∧
    primeMask.testBit (50*32+i.val+1+prefixValues[witness (50*32+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_33 : ∀ i : Fin 50,
    0< witness (50*33+i.val+1) ∧ witness (50*33+i.val+1)≤51 ∧
    primeMask.testBit (50*33+i.val+1+prefixValues[witness (50*33+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_34 : ∀ i : Fin 50,
    0< witness (50*34+i.val+1) ∧ witness (50*34+i.val+1)≤51 ∧
    primeMask.testBit (50*34+i.val+1+prefixValues[witness (50*34+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_35 : ∀ i : Fin 50,
    0< witness (50*35+i.val+1) ∧ witness (50*35+i.val+1)≤51 ∧
    primeMask.testBit (50*35+i.val+1+prefixValues[witness (50*35+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_36 : ∀ i : Fin 50,
    0< witness (50*36+i.val+1) ∧ witness (50*36+i.val+1)≤51 ∧
    primeMask.testBit (50*36+i.val+1+prefixValues[witness (50*36+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_37 : ∀ i : Fin 50,
    0< witness (50*37+i.val+1) ∧ witness (50*37+i.val+1)≤51 ∧
    primeMask.testBit (50*37+i.val+1+prefixValues[witness (50*37+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_38 : ∀ i : Fin 50,
    0< witness (50*38+i.val+1) ∧ witness (50*38+i.val+1)≤51 ∧
    primeMask.testBit (50*38+i.val+1+prefixValues[witness (50*38+i.val+1)]!)=true := by
  decide +kernel

set_option maxRecDepth 6000 in
private lemma witness_block_39 : ∀ i : Fin 50,
    0< witness (50*39+i.val+1) ∧ witness (50*39+i.val+1)≤51 ∧
    primeMask.testBit (50*39+i.val+1+prefixValues[witness (50*39+i.val+1)]!)=true := by
  decide +kernel

lemma witness_blocks (b : Fin 40) : ∀ i : Fin 50,
    0< witness (50*b.val+i.val+1) ∧ witness (50*b.val+i.val+1)≤51 ∧
    primeMask.testBit (50*b.val+i.val+1+prefixValues[witness (50*b.val+i.val+1)]!)=true := by
  fin_cases b
  · exact witness_block_0
  · exact witness_block_1
  · exact witness_block_2
  · exact witness_block_3
  · exact witness_block_4
  · exact witness_block_5
  · exact witness_block_6
  · exact witness_block_7
  · exact witness_block_8
  · exact witness_block_9
  · exact witness_block_10
  · exact witness_block_11
  · exact witness_block_12
  · exact witness_block_13
  · exact witness_block_14
  · exact witness_block_15
  · exact witness_block_16
  · exact witness_block_17
  · exact witness_block_18
  · exact witness_block_19
  · exact witness_block_20
  · exact witness_block_21
  · exact witness_block_22
  · exact witness_block_23
  · exact witness_block_24
  · exact witness_block_25
  · exact witness_block_26
  · exact witness_block_27
  · exact witness_block_28
  · exact witness_block_29
  · exact witness_block_30
  · exact witness_block_31
  · exact witness_block_32
  · exact witness_block_33
  · exact witness_block_34
  · exact witness_block_35
  · exact witness_block_36
  · exact witness_block_37
  · exact witness_block_38
  · exact witness_block_39

lemma witnesses_checked (i : Fin 2000) :
    0< witness (i.val+1) ∧ witness (i.val+1)≤51 ∧
    (i.val+1+prefixValues[witness (i.val+1)]!).Prime := by
  have h := witness_blocks ⟨i.val/50,by omega⟩ ⟨i.val%50,by omega⟩
  have he : 50*(i.val/50)+i.val%50=i.val := by omega
  have h' : 0< witness (i.val+1) ∧ witness (i.val+1)≤51 ∧
      primeMask.testBit (i.val+1+prefixValues[witness (i.val+1)]!)=true := by
    simpa only [he] using h
  exact ⟨h'.1,h'.2.1,primeMask_sound h'.2.2⟩

/-- Every positive n through2000 has a witness among the first51 partial sums. -/
theorem finite_witness {n : ℕ} (hn : 0< n) (hb : n≤2000) :
    ∃ k : ℕ, 0< k ∧ k≤51 ∧ (n+∑ j ∈ range k,sg j).Prime := by
  have h := witnesses_checked ⟨n-1,by omega⟩
  have he : n-1+1=n := by omega
  simp only [he] at h
  exact ⟨witness n,h.1,h.2.1,by rw [prefix_eq h.2.1];exact h.2.2⟩

set_option maxRecDepth 4000 in
private lemma sharp_checked : ∀ i : Fin 51, 0< i.val →
    ¬(1063+prefixValues[i.val]!).Prime := by
  intro i
  fin_cases i <;> norm_num [prefixValues]

/-- No positive witness smaller than51 works at1063. -/
theorem sharp {k : ℕ} (hk : 0< k) (hb : k<51) :
    ¬(1063+∑ j ∈ range k,sg j).Prime := by
  rw [prefix_eq (by omega)]
  exact sharp_checked ⟨k,hb⟩ hk

/-- The bound51 is attained in the finite interval. -/
theorem least_at_1063 :
    (1063+∑ j ∈ range 51,sg j).Prime ∧
      ∀ k : ℕ, 0< k → k<51 → ¬(1063+∑ j ∈ range k,sg j).Prime := by
  obtain ⟨k,hk,hb,hp⟩ := finite_witness (n:=1063) (by decide) (by decide)
  have he : k=51 := by
    by_contra hn
    exact sharp hk (by omega) hp
  subst k
  exact ⟨hp,fun _ hk hb => sharp hk hb⟩

end SophieFinite

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := by
  intro n hn hb
  obtain ⟨k,hk,_,hp⟩ := SophieFinite.finite_witness hn hb
  exact ⟨k,hk,hp⟩


section
/-! The classical factorial composite-interval construction, uniformly translated
by every member of a fixed finite prefix-sum family. -/
namespace SophieObstruction
open Finset

theorem bounded_prefix_obstruction (s : ℕ→ℕ) (K L B : ℕ) :
    ∃ N : ℕ, B ≤ N ∧ 0 < N ∧ ∀ t ≤ L, ∀ k ≤ K,
      ¬(N+t+∑i∈range k,s i).Prime := by
  let D := B+L+(∑i∈range K,s i)+2
  let N := D.factorial+2
  have hfac := Nat.self_le_factorial D
  have hfpos := Nat.factorial_pos D
  refine ⟨N,by dsimp [N,D] at *;omega,by dsimp[N];omega,?_⟩
  intro t ht k hk hprime
  have hs : (∑i∈range k,s i) ≤ ∑i∈range K,s i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  let d := 2+t+∑i∈range k,s i
  have hdpos:0 < d := by dsimp[d];omega
  have hdb:d ≤ D := by dsimp[d,D];omega
  have hd : d  ∣  D.factorial := Nat.dvd_factorial hdpos hdb
  have hval : N+t+(∑i∈range k,s i)=D.factorial+d := by dsimp[N,d];omega
  have hdval : d  ∣  N+t+∑i∈range k,s i := by
    rw [hval]
    exact dvd_add hd (dvd_refl d)
  rcases (Nat.dvd_prime hprime).mp hdval with h|h
  · dsimp[d] at h
    omega
  · rw [hval] at h
    omega

lemma prefix_eq_min (s : ℕ→ℕ) (K : ℕ) (hz:∀i,K ≤ i→s i=0) (k : ℕ) :
    (∑i∈range k,s i)=∑i∈range (min k K),s i := by
  symm
  apply Finset.sum_subset (Finset.range_mono (min_le_left k K))
  intro i hi hnot
  have hi':i < k := mem_range.mp hi
  have hnot':¬i < min k K := by simpa using hnot
  exact hz i (by omega)

theorem eventually_zero_obstruction (s : ℕ→ℕ) (K : ℕ)
    (hz:∀i,K ≤ i→s i=0) (L B : ℕ) :
    ∃N:ℕ,B ≤ N ∧ 0 < N ∧ ∀t ≤ L,∀k:ℕ,¬(N+t+∑i∈range k,s i).Prime := by
  obtain ⟨N,hB,hN,hall⟩ := bounded_prefix_obstruction s K L B
  refine ⟨N,hB,hN,?_⟩
  intro t ht k
  rw [prefix_eq_min s K hz k]
  exact hall t ht (min k K) (min_le_right k K)

end SophieObstruction


/-!
# Necessary infinitude and unbounded witness complexity for A066818

The registered statement and enumeration convention are by @jarrettbranch.
The existing finite/tail reduction is by @goldjoshua81-dev. The factorial
obstruction is classical; its uniform prefix-sum specialization and the exact
registered implication are formalized here by @follperson with OpenAI Codex.
-/
namespace SophieObstruction
open OMA.S_oeis_a066818 Finset

/-- Every fixed bound on the number of summands fails on arbitrarily long,
arbitrarily distant intervals, independently of any conjecture about SG primes. -/
theorem bounded_witness_intervals (K L B : ℕ) :
    ∃N:ℕ,B ≤ N ∧ 0 < N ∧ ∀t ≤ L,∀k ≤ K,
      ¬(N+t+∑i∈range k,sg i).Prime :=
  bounded_prefix_obstruction sg K L B

/-- Nat.nth defaults to zero after the cardinality of a finite predicate. -/
theorem finite_sg_tail_zero
    (hf:({p:ℕ | p.Prime ∧ (2*p+1).Prime}:Set ℕ).Finite) :
    ∀i,hf.toFinset.card ≤ i→sg i=0 := by
  intro i hi
  exact Nat.nth_of_card_le hf hi

/-- If the SG prime set were finite, arbitrarily long distant intervals would
fail for every number of summands, not just a fixed bound. -/
theorem finite_sg_obstruction
    (hf:({p:ℕ | p.Prime ∧ (2*p+1).Prime}:Set ℕ).Finite) (L B:ℕ) :
    ∃N:ℕ,B ≤ N ∧ 0 < N ∧ ∀t ≤ L,∀k:ℕ,
      ¬(N+t+∑i∈range k,sg i).Prime :=
  eventually_zero_obstruction sg hf.toFinset.card (finite_sg_tail_zero hf) L B

/-- Even eventual truth of the assertion already forces SG infinitude. -/
theorem tail_implies_sophie_germain_infinite (B : ℕ)
    (htail : ∀n:ℕ,B < n→∃k:ℕ,0 < k ∧ (n+∑i∈range k,sg i).Prime) :
    ({p:ℕ | p.Prime ∧ (2*p+1).Prime}:Set ℕ).Infinite := by
  intro hf
  obtain ⟨N,hB,hN,hall⟩ := finite_sg_obstruction hf 0 (B+1)
  obtain ⟨k,hk,hprime⟩ := htail N (by omega)
  exact hall 0 (by omega) k (by simpa using hprime)

/-- The exact registered all-positive-input assertion implies infinitely many
Sophie Germain primes. No unproved enumeration infinitude is built into sg. -/
theorem root_implies_sophie_germain_infinite
    (hroot:∀n:ℕ,0 < n→∃k:ℕ,0 < k ∧ (n+∑i∈range k,sg i).Prime) :
    ({p:ℕ | p.Prime ∧ (2*p+1).Prime}:Set ℕ).Infinite := by
  intro hf
  obtain ⟨N,hB,hN,hall⟩ := finite_sg_obstruction hf 0 1
  obtain ⟨k,hk,hprime⟩ := hroot N hN
  exact hall 0 (by omega) k (by simpa using hprime)

end SophieObstruction
end


section
/-! An elementary lower bound for the Selberg denominator. Every integer is a
square times a squarefree integer; the reciprocal square sum is at most2.
No prime-number theorem or optimized sieve weights are assumed. -/
namespace SelbergElementary
open Finset
open scoped Classical

lemma reciprocal_squares_sum_le_two (z : ℕ) :
    (∑s∈Icc 1 z,(1:ℝ)/(s:ℝ)^2)  ≤  2 := by
  have he : Ioo 0 (z+1)=Icc 1 z := by
    ext i
    simp only [mem_Ioo,mem_Icc]
    omega
  simpa [he,one_div] using (sum_Ioo_inv_sq_le (α:=ℝ) 0 (z+1))

/-- Reciprocal squarefree weights already capture at least half the harmonic sum. -/
lemma harmonic_le_twice_squarefree_reciprocals (z : ℕ) :
    (∑n∈Icc 1 z,(1:ℝ)/n)  ≤ 
      2*(∑d∈(Icc 1 z).filter Squarefree,(1:ℝ)/d) := by
  classical
  choose d s heq hfree using Nat.sq_mul_squarefree
  let f (n:ℕ) : ℕ×ℕ := (d n,s n)
  have hinj : Function.Injective f := by
    intro a b hab
    have hd : d a=d b := congrArg Prod.fst hab
    have hs : s a=s b := congrArg Prod.snd hab
    calc a=(s a)^2*d a := (heq a).symm
         _=(s b)^2*d b := by rw [hd,hs]
         _=b := heq b
  let D := (Icc 1 z).filter Squarefree
  let S := Icc 1 z
  have hsub : (Icc 1 z).image f  ⊆  D×ˢS := by
    intro pair hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    obtain ⟨hn1,hnz⟩ := mem_Icc.mp hn
    have hnpos : 0 < n := by omega
    have hdpos : 0 < d n := Nat.pos_of_ne_zero (hfree n).ne_zero
    have hspos : 0 < s n := by
      by_contra h
      have hs0:s n=0 := by omega
      have h:=heq n
      rw [hs0] at h
      simp only [zero_pow (by decide : 2≠0),zero_mul] at h
      omega
    have hdvd : d n ∣ n := ⟨(s n)^2,(heq n).symm.trans (by ring)⟩
    have hsdvd : s n ∣ n := ⟨s n*d n,(heq n).symm.trans (by ring)⟩
    have hdz : d n ≤ z := (Nat.le_of_dvd hnpos hdvd).trans hnz
    have hsz : s n ≤ z := (Nat.le_of_dvd hnpos hsdvd).trans hnz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos,hdz⟩,hfree n⟩,
      mem_Icc.mpr ⟨hspos,hsz⟩⟩
  have hvalue (n:ℕ) : (1:ℝ)/n=(1:ℝ)/(d n)*(1/(s n:ℝ)^2) := by
    have h : (s n:ℝ)^2*(d n:ℝ)=(n:ℝ) := by exact_mod_cast heq n
    rw [←h]
    simp [div_eq_mul_inv,mul_comm]
  have he : (∑n∈Icc 1 z,(1:ℝ)/n)=
      ∑p∈(Icc 1 z).image f,(1:ℝ)/p.1*(1/(p.2:ℝ)^2) := by
    rw [Finset.sum_image]
    · exact sum_congr rfl (fun n _=>hvalue n)
    · exact fun a _ b _ h=>hinj h
  have hsquare : (∑s∈S,(1:ℝ)/(s:ℝ)^2) ≤ 2 := reciprocal_squares_sum_le_two z
  have hD : 0 ≤ ∑d∈D,(1:ℝ)/d := by positivity
  calc (∑n∈Icc 1 z,(1:ℝ)/n) =
         ∑p∈(Icc 1 z).image f,(1:ℝ)/p.1*(1/(p.2:ℝ)^2) := he
       _  ≤  ∑p∈D×ˢS,(1:ℝ)/p.1*(1/(p.2:ℝ)^2) :=
         sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
       _ = (∑d∈D,(1:ℝ)/d)*(∑s∈S,(1:ℝ)/(s:ℝ)^2) := by
         rw [sum_product,sum_mul_sum]
       _  ≤  (∑d∈D,(1:ℝ)/d)*2 := mul_le_mul_of_nonneg_left hsquare hD
       _ = 2*(∑d∈(Icc 1 z).filter Squarefree,(1:ℝ)/d) := by ring

/-- A usable elementary lower bound for G(z)=sum_{d ≤ z,squarefree}1/phi(d). -/
theorem harmonic_le_twice_selberg_sum (z : ℕ) :
    (∑n∈Icc 1 z,(1:ℝ)/n)  ≤ 
      2*(∑d∈(Icc 1 z).filter Squarefree,(1:ℝ)/(d.totient:ℝ)) := by
  have ht : (∑d∈(Icc 1 z).filter Squarefree,(1:ℝ)/d)  ≤ 
      ∑d∈(Icc 1 z).filter Squarefree,(1:ℝ)/(d.totient:ℝ) := by
    apply sum_le_sum
    intro d hd
    have hdpos : 0 < d := by have h:=(mem_Icc.mp (mem_filter.mp hd).1).1;omega
    exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.totient_pos.mpr hdpos))
      (by exact_mod_cast Nat.totient_le d)
  exact (harmonic_le_twice_squarefree_reciprocals z).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem selberg_sum_lower (z : ℕ) :
    (1/2:ℝ)*(∑n∈Icc 1 z,(1:ℝ)/n)  ≤ 
      ∑d∈(Icc 1 z).filter Squarefree,(1:ℝ)/(d.totient:ℝ) := by
  have h:=harmonic_le_twice_selberg_sum z
  linarith

end SelbergElementary
end


section
namespace SelbergElementary
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical

lemma sum_totient_common_divisors (n k : ℕ) (hn : 0  <  n) :
    (∑d∈n.divisors,if d ∣ k then (d.totient:ℝ) else 0)=(n.gcd k:ℝ) := by
  have hf : n.divisors.filter (fun d=>d ∣ k)=(n.gcd k).divisors := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,Nat.gcd_eq_zero_iff,hn.ne']
  rw [←sum_filter,hf]
  exact_mod_cast Nat.sum_totient (n.gcd k)

lemma moebius_gcd_one_side (r k : ℕ) (hr : 0  <  r) :
    (∑d∈r.divisors,(μ (r/d):ℝ)*(d.gcd k:ℝ))=
      if r ∣ k then (r.totient:ℝ) else 0 := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=fun d=>if d ∣ k then (d.totient:ℝ) else 0)
    (g:=fun n=>(n.gcd k:ℝ))).mp (fun n hn=>sum_totient_common_divisors n k hn) r hr
  rw [Nat.sum_divisorsAntidiagonal' (f:=fun a b => (μ a:ℝ)*(b.gcd k:ℝ))] at h
  exact h

/-- Double Möbius inversion diagonalizes the gcd kernel, without a squarefree hypothesis. -/
theorem moebius_quotient_gcd_orthogonal (r s : ℕ) (hr : 0  <  r) (hs : 0  <  s) :
    (∑d∈r.divisors,∑e∈s.divisors,
      (μ (r/d):ℝ)*(μ (s/e):ℝ)*(d.gcd e:ℝ))=
      if r=s then (r.totient:ℝ) else 0 := by
  have hid (n:ℕ) (hn:0  <  n) :
      (∑e∈n.divisors,if e=r then (r.totient:ℝ) else 0)=
        if r ∣ n then (r.totient:ℝ) else 0 := by
    simp [Nat.mem_divisors,hn.ne']
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=fun e=>if e=r then (r.totient:ℝ) else 0)
    (g:=fun n=>if r ∣ n then (r.totient:ℝ) else 0)).mp hid s hs
  rw [Nat.sum_divisorsAntidiagonal' (f:=fun a b =>
    (μ a:ℝ)*(if r ∣ b then (r.totient:ℝ) else 0))] at h
  calc (∑d∈r.divisors,∑e∈s.divisors,
         (μ (r/d):ℝ)*(μ (s/e):ℝ)*(d.gcd e:ℝ))=
         ∑e∈s.divisors,(μ (s/e):ℝ)*
           (∑d∈r.divisors,(μ (r/d):ℝ)*(d.gcd e:ℝ)) := by
         rw [sum_comm]
         apply sum_congr rfl
         intro e he
         rw [mul_sum]
         apply sum_congr rfl
         intro d hd
         ring
       _ = ∑e∈s.divisors,(μ (s/e):ℝ)*
           (if r ∣ e then (r.totient:ℝ) else 0) := by
         apply sum_congr rfl
         intro e he
         rw [moebius_gcd_one_side r e hr]
       _ = if r=s then (r.totient:ℝ) else 0 := by
         simpa only [eq_comm] using h

lemma moebius_squarefree_divisor (r d : ℕ) (hr : Squarefree r) (hd:d ∣ r) :
    (μ d:ℝ)=(μ r:ℝ)*(μ (r/d):ℝ) := by
  have he : d*(r/d)=r := Nat.mul_div_cancel' hd
  have hc : d.Coprime (r/d) := Nat.coprime_of_squarefree_mul (he.symm ▸ hr)
  have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
  rw [he] at hm
  have hq : r/d ∣ r := ⟨d,by simpa only [mul_comm] using he.symm⟩
  have hs := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hr.squarefree_of_dvd hq)
  have hmR : (μ r:ℝ)=(μ d:ℝ)*(μ (r/d):ℝ) := by exact_mod_cast hm
  have hsR : (μ (r/d):ℝ)^2=1 := by exact_mod_cast hs
  rw [hmR,mul_assoc,←pow_two,hsR,mul_one]

/-- The squarefree divisor-Möbius functions are orthogonal for the gcd kernel. -/
theorem moebius_gcd_orthogonal (r s : ℕ) (hr : Squarefree r) (hs : Squarefree s) :
    (∑d∈r.divisors,∑e∈s.divisors,
      (μ d:ℝ)*(μ e:ℝ)*(d.gcd e:ℝ))=
      if r=s then (r.totient:ℝ) else 0 := by
  have hscale : (∑d∈r.divisors,∑e∈s.divisors,
      (μ d:ℝ)*(μ e:ℝ)*(d.gcd e:ℝ))=
      (μ r:ℝ)*(μ s:ℝ)*(∑d∈r.divisors,∑e∈s.divisors,
        (μ (r/d):ℝ)*(μ (s/e):ℝ)*(d.gcd e:ℝ)) := by
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro e he
    rw [moebius_squarefree_divisor r d hr (Nat.dvd_of_mem_divisors hd),
      moebius_squarefree_divisor s e hs (Nat.dvd_of_mem_divisors he)]
    ring
  rw [hscale,moebius_quotient_gcd_orthogonal r s
    (Nat.pos_of_ne_zero hr.ne_zero) (Nat.pos_of_ne_zero hs.ne_zero)]
  by_cases h:r=s
  · subst s
    have hm : (μ r:ℝ)^2=1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr
    simp only [ite_true,←pow_two,hm,one_mul]
  · simp only [if_neg h,mul_zero]

end SelbergElementary
end


section
open Finset

namespace PeSieve

lemma ioc_multiples (M N d : ℕ) :
    ((Ioc M (M+N)).filter (d ∣ ·)).card + M / d = (M+N)/d := by
  have h := Nat.Ioc_filter_dvd_card_eq_div (M+N) d
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le M) (Nat.le_add_right M N),
    filter_union, card_union_of_disjoint, Nat.Ioc_filter_dvd_card_eq_div] at h
  · omega
  · apply disjoint_left.mpr
    intro n h₁ h₂
    have h₁ := (mem_Ioc.mp (mem_filter.mp h₁).1).2
    have h₂ := (mem_Ioc.mp (mem_filter.mp h₂).1).1
    omega

/-- The number of multiples in any interval differs from its length divided by
the modulus by at most one. Translating by a whole period covers M=0 as well. -/
theorem multiples_discrepancy (M N d : ℕ) (hd : 0 < d) :
    |(((Ico M (M+N)).filter (d ∣ ·)).card : ℝ) - (N:ℝ)/d| ≤ 1 := by
  classical
  let a := M+d-1
  have he : ((Ico M (M+N)).filter (d ∣ ·)).card =
      ((Ioc a (a+N)).filter (d ∣ ·)).card := by
    apply card_bij' (fun n _ => n+d) (fun n _ => n-d)
    · intro n hn
      obtain ⟨hi,hdiv⟩ := mem_filter.mp hn
      have hi := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by dsimp [a]; omega), dvd_add hdiv (dvd_refl _)⟩
    · intro n hn
      obtain ⟨hi,hdiv⟩ := mem_filter.mp hn
      have hi := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr (by dsimp [a] at *; omega), Nat.dvd_sub hdiv (dvd_refl _)⟩
    · intro n _
      omega
    · intro n hn
      have hi := mem_Ioc.mp (mem_filter.mp hn).1
      dsimp [a] at *
      omega
  rw [he]
  have hc := ioc_multiples a N d
  have hr (v : ℕ) : (v / d : ℕ) * d ≤ v ∧ v < (v / d : ℕ) * d + d := by
    have he := Nat.mod_add_div v d
    have hl := Nat.mod_lt v hd
    rw [Nat.mul_comm] at he
    omega
  have hc' : (((Ioc a (a+N)).filter (d ∣ ·)).card : ℝ) + (a/d : ℕ) = ((a+N)/d : ℕ) := by exact_mod_cast hc
  have hr₁ : ((a / d : ℕ):ℝ) * d ≤ a ∧ (a:ℝ) < ((a / d : ℕ):ℝ)*d + d := by exact_mod_cast hr a
  have hr₂ : (((a+N) / d : ℕ):ℝ) * d ≤ (a:ℝ)+N ∧ (a:ℝ)+N < (((a+N) / d : ℕ):ℝ)*d + d := by exact_mod_cast hr (a+N)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm := congrArg (fun x : ℝ => x*d) hc'
  change (_ + _) * (d : ℝ) = _ * _ at hm
  let C := ((Ioc a (a+N)).filter (d ∣ ·)).card
  change ((C:ℝ) + _) * _ = _ at hm
  change |(C:ℝ) - (N:ℝ)/d| ≤ 1
  have hupper : (N:ℝ)/d ≤ C+1 := (div_le_iff₀ hd').mpr (by
    nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2])
  have hlower : (C:ℝ)-1 ≤ (N:ℝ)/d := (le_div_iff₀ hd').mpr (by
    nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PeSieve
end


section
open Finset
namespace PeSieve

/-- A finite weighted family of divisibility tests has its expected quadratic
mean on an arbitrary interval, with an error controlled by the weights. -/
theorem second_moment {ι : Type*} (A : Finset ι) (d : ι → ℕ) (v : ι → ℝ)
    (hd : ∀ i ∈ A, 0 < d i) (M N : ℕ) :
    (∑ n ∈ Ico M (M+N), (∑ i ∈ A, if d i ∣ n then v i else 0)^2) ≤
    N * (∑ i ∈ A, ∑ j ∈ A, v i * v j / (Nat.lcm (d i) (d j) : ℝ)) +
      (∑ i ∈ A, |v i|)^2 := by
  classical
  let C := fun k : ℕ => (((Ico M (M+N)).filter (k ∣ ·)).card : ℝ)
  let T := fun (n : ℕ) (i j : ι) =>
    (if d i ∣ n then v i else 0) * (if d j ∣ n then v j else 0)
  have hpair (i j : ι) :
      ∑ n ∈ Ico M (M+N), T n i j = C (Nat.lcm (d i) (d j)) * (v i * v j) := by
    calc
      _ = ∑ n ∈ Ico M (M+N), if Nat.lcm (d i) (d j) ∣ n then v i * v j else 0 := by
        apply sum_congr rfl
        intro n hn
        dsimp [T]
        by_cases hi : d i ∣ n <;> by_cases hj : d j ∣ n <;> simp [Nat.lcm_dvd_iff,hi,hj]
      _ = _ := by rw [← sum_filter]; simp [C]
  have hterm (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A) :
      C (Nat.lcm (d i) (d j)) * (v i*v j) ≤
      N * (v i*v j/(Nat.lcm (d i) (d j):ℝ)) + |v i| * |v j| := by
    let L := Nat.lcm (d i) (d j)
    have hx := multiples_discrepancy M N L (Nat.lcm_pos (hd i hi) (hd j hj))
    change |C L - (N:ℝ)/L| ≤ 1 at hx
    have he := (le_abs_self ((C L - (N:ℝ)/L)*(v i*v j))).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _) :
        |(C L - (N:ℝ)/L)*(v i*v j)| ≤ 1* |v i*v j|)
    rw [one_mul, abs_mul] at he
    change C L * (v i * v j) ≤ (N:ℝ) * (v i*v j/L) + _
    linarith only [he, show (N:ℝ) * (v i*v j/L) = ((N:ℝ)/L)*(v i*v j) by ring,
      show (C L - (N:ℝ)/L)*(v i*v j) = C L*(v i*v j) - ((N:ℝ)/L)*(v i*v j) by ring]
  calc
    _ = ∑ n ∈ Ico M (M+N), ∑ i ∈ A, ∑ j ∈ A, T n i j := by
      simp only [sq, sum_mul_sum, T]
    _ = ∑ i ∈ A, ∑ j ∈ A, ∑ n ∈ Ico M (M+N), T n i j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = ∑ i ∈ A, ∑ j ∈ A, C (Nat.lcm (d i) (d j))*(v i*v j) := by simp_rw [hpair]
    _ ≤ ∑ i ∈ A, ∑ j ∈ A,
        (N * (v i*v j/(Nat.lcm (d i) (d j):ℝ)) + |v i| * |v j|) := by
      exact sum_le_sum (fun i hi => sum_le_sum (hterm i hi))
    _ = _ := by rw [sq, sum_mul_sum]; simp only [sum_add_distrib, mul_sum]

end PeSieve
end


section
open Finset
open scoped ArithmeticFunction.Moebius

namespace SelbergWindow

/-- Nonzero squarefree moduli up to the sieve cutoff. -/
def moduli (z : ℕ) : Finset ℕ := (Icc 1 z).filter Squarefree

def terms (z : ℕ) : Finset (Σ _ : ℕ, ℕ) := (moduli z).sigma Nat.divisors

noncomputable def mass (z : ℕ) : ℝ := ∑ r ∈ moduli z, 1 / (r.totient:ℝ)

noncomputable def weight (a : Σ _ : ℕ, ℕ) : ℝ :=
  (μ a.2:ℝ) * (a.2:ℝ) / (a.1.totient:ℝ)

lemma mem_moduli {z r : ℕ} (hr : r ∈ moduli z) :
    (1 ≤ r ∧ r ≤ z) ∧ Squarefree r := by simpa [moduli] using hr

lemma weight_sum_le (z : ℕ) : (∑ a ∈ terms z, |weight a|) ≤ (z:ℝ)^3 := by
  have hcard : (moduli z).card ≤ z :=
    (card_filter_le _ _).trans (by simp)
  have hterms : (terms z).card ≤ z*z := by
    rw [terms, card_sigma]
    calc
      _ ≤ ∑ _r ∈ moduli z, z := by
        exact sum_le_sum (fun r hr => (Nat.card_divisors_le_self r).trans (mem_moduli hr).1.2)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right z hcard
  have hw (a : Σ _ : ℕ, ℕ) (ha : a ∈ terms z) : |weight a| ≤ z := by
    obtain ⟨hr,hd⟩ := mem_sigma.mp ha
    have h := mem_moduli hr
    have hpos : (1:ℝ) ≤ a.1.totient := by exact_mod_cast (Nat.totient_pos.mpr h.1.1)
    have hm : |(μ a.2 : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=a.2))
    have hdz : (a.2:ℝ) ≤ z := by exact_mod_cast (Nat.le_of_dvd h.1.1 (Nat.dvd_of_mem_divisors hd)).trans h.1.2
    simp only [weight, abs_div, abs_mul, Nat.abs_cast]
    apply (div_le_iff₀ (by linarith)).mpr
    calc
      _ ≤ 1 * (a.2:ℝ) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ (z:ℝ)*1 := by simpa using hdz
      _ ≤ _ := mul_le_mul_of_nonneg_left hpos (by positivity)
  calc
    _ ≤ ∑ _a ∈ terms z, (z:ℝ) := sum_le_sum hw
    _ = ((terms z).card:ℝ)*z := by simp
    _ ≤ (((z*z:ℕ):ℝ)) * z := by exact_mod_cast (Nat.mul_le_mul_right z hterms)
    _ = _ := by push_cast; ring

lemma mass_one_le {z : ℕ} (hz : 1 ≤ z) : 1 ≤ mass z := by
  have h1 : 1 ∈ moduli z := by simp [moduli,hz]
  have h := single_le_sum (f:=fun r : ℕ => 1/(r.totient:ℝ))
    (fun r _ => by positivity) h1
  simpa [mass] using h

lemma log_le_twice_mass (z : ℕ) : Real.log (z+1:ℝ) ≤ 2*mass z := by
  have hh := SelbergElementary.harmonic_le_twice_selberg_sum z
  have h := log_add_one_le_harmonic z
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simpa [mass,moduli] using (show Real.log (z+1:ℝ) ≤
      2 * (∑ d ∈ (Icc 1 z).filter Squarefree, 1/(d.totient:ℝ)) by
    exact (by simpa using h : Real.log (z+1:ℝ) ≤ ∑ i ∈ Icc 1 z, (1:ℝ)/i).trans hh)

lemma sum_at_prime {z p : ℕ} (hp : p.Prime) (hz : z < p) :
    (∑ a ∈ terms z, if a.2 ∣ p then weight a else 0) = mass z := by
  rw [terms, sum_sigma, mass]
  apply sum_congr rfl
  intro r hr
  have h := mem_moduli hr
  calc
    _ = ∑ d ∈ r.divisors, if d = 1 then 1/(r.totient:ℝ) else 0 := by
      apply sum_congr rfl
      intro d hd
      have hdp : d ≠ p := ne_of_lt ((Nat.le_of_dvd h.1.1 (Nat.dvd_of_mem_divisors hd)).trans_lt (h.1.2.trans_lt hz))
      by_cases h1 : d=1
      · subst d; simp [weight]
      · simp [Nat.dvd_prime hp,h1,hdp]
    _ = _ := by simp [show r ≠ 0 by omega]

end SelbergWindow
end


section
open Finset
open scoped ArithmeticFunction.Moebius
namespace SelbergWindow

lemma main_term (z : ℕ)
    (ortho : ∀ r s : ℕ, Squarefree r → Squarefree s →
      (∑ d ∈ r.divisors, ∑ e ∈ s.divisors, (μ d:ℝ)*(μ e:ℝ)*(d.gcd e:ℝ)) =
        if r=s then (r.totient:ℝ) else 0) :
    (∑ a ∈ terms z, ∑ b ∈ terms z, weight a * weight b /
      (Nat.lcm a.2 b.2:ℝ)) = mass z := by
  have entry (r s d e : ℕ) (hd : d ∈ r.divisors) (he : e ∈ s.divisors) :
      weight ⟨r,d⟩ * weight ⟨s,e⟩ / (Nat.lcm d e:ℝ) =
        ((μ d:ℝ)*(μ e:ℝ)*(Nat.gcd d e:ℝ))/(r.totient*s.totient:ℝ) := by
    have hde : (d:ℝ)*e/(Nat.lcm d e:ℝ) = (Nat.gcd d e:ℝ) := by
      apply (div_eq_iff (by exact_mod_cast (Nat.lcm_pos (Nat.pos_of_mem_divisors hd)
        (Nat.pos_of_mem_divisors he)).ne')).mpr
      exact_mod_cast (Nat.gcd_mul_lcm d e).symm
    rw [← hde]
    unfold weight
    ring
  rw [terms, sum_sigma, mass]
  simp_rw [sum_sigma]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]
  calc
    _ = ∑ s ∈ moduli z, (if r=s then (r.totient:ℝ) else 0) /
        (r.totient*s.totient:ℝ) := by
      apply sum_congr rfl
      intro s hs
      rw [← ortho r s (mem_moduli hr).2 (mem_moduli hs).2, sum_div]
      apply sum_congr rfl
      intro d hd
      rw [sum_div]
      exact sum_congr rfl (fun e he => entry r s d e hd he)
    _ = _ := by
      simp_rw [ite_div, zero_div]
      simp only [sum_ite_eq, if_pos hr]
      have hp : (r.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (mem_moduli hr).1.1).ne'
      field_simp

end SelbergWindow
end


section
open Finset
open scoped ArithmeticFunction.Moebius

namespace SelbergWindow

/-- The square of the truncated divisor sum majorizes the indicator of any
prime larger than z. Averaging and diagonalizing yields a uniform bound. -/
theorem prime_interval_of_orthogonal
    (ortho : ∀ r s : ℕ, Squarefree r → Squarefree s →
      (∑ d ∈ r.divisors, ∑ e ∈ s.divisors, (μ d:ℝ)*(μ e:ℝ)*(d.gcd e:ℝ)) =
        if r=s then (r.totient:ℝ) else 0)
    (z : ℕ) (hz : 1 ≤ z) (M N : ℕ) :
    (((Ico M (M+N)).filter Nat.Prime).card:ℝ) ≤
      z + (N:ℝ)*2/Real.log (z+1:ℝ) + (z:ℝ)^6 := by
  classical
  let I := Ico M (M+N)
  let P := I.filter (fun n => n.Prime ∧ z < n)
  let F := fun n : ℕ => ∑ a ∈ terms z, if a.2 ∣ n then weight a else 0
  have main := PeSieve.second_moment (terms z) (fun a => a.2) weight
    (fun a ha => Nat.pos_of_mem_divisors (mem_sigma.mp ha).2) M N
  rw [main_term z ortho] at main
  have hw := weight_sum_le z
  have hsq : (∑ a ∈ terms z, |weight a|)^2 ≤ (z:ℝ)^6 := by
    calc
      _ ≤ ((z:ℝ)^3)^2 := pow_le_pow_left₀ (by positivity) hw 2
      _ = _ := by ring
  have hpin : (P.card:ℝ)*(mass z)^2 ≤ (N:ℝ)*mass z + (z:ℝ)^6 := by
    calc
      _ = ∑ n ∈ P, (mass z)^2 := by simp
      _ = ∑ n ∈ P, (F n)^2 := by
        apply sum_congr rfl
        intro n hn
        obtain ⟨_, hp, ht⟩ := mem_filter.mp hn
        rw [show F n = mass z from sum_at_prime hp ht]
      _ ≤ ∑ n ∈ I, (F n)^2 := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := main.trans (add_le_add (le_refl _) hsq)
  have hG := mass_one_le hz
  have hGp : 0 < mass z := by linarith
  have hL : 0 < Real.log (z+1:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z+1 by omega))
  have hGsq : 1 ≤ (mass z)^2 := by nlinarith
  have hpbound : (P.card:ℝ) ≤ (N:ℝ) * 2/Real.log (z+1:ℝ) + (z:ℝ)^6 := by
    calc
      _ ≤ ((N:ℝ)*mass z + (z:ℝ)^6) / (mass z)^2 := (le_div_iff₀ (sq_pos_of_pos hGp)).mpr hpin
      _ = (N:ℝ)/mass z + (z:ℝ)^6/(mass z)^2 := by field_simp
      _ ≤ (N:ℝ)*2/Real.log (z+1:ℝ) + (z:ℝ)^6 := by
        apply add_le_add
        · apply (div_le_div_iff₀ hGp hL).mpr
          have := mul_le_mul_of_nonneg_left (log_le_twice_mass z) (show (0:ℝ)≤N by positivity)
          linarith [show (N:ℝ)*(2*mass z) = N*2*mass z by ring]
        · exact div_le_self (by positivity) hGsq
  have hcount : (I.filter Nat.Prime).card ≤ z + P.card := by
    have sub : I.filter Nat.Prime ⊆ Icc 1 z ∪ P := by
      intro n hn
      obtain ⟨hi,hp⟩ := mem_filter.mp hn
      by_cases hs : n ≤ z
      · exact mem_union_left _ (mem_Icc.mpr ⟨hp.one_le,hs⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,hp,by omega⟩)
    exact (card_le_card sub).trans (by simpa using card_union_le (Icc 1 z) P)
  change ((I.filter Nat.Prime).card:ℝ) ≤ _
  have hc : ((I.filter Nat.Prime).card:ℝ) ≤ (z:ℝ) + P.card := by exact_mod_cast hcount
  linarith

end SelbergWindow
end


section
open Filter
open scoped Topology
namespace SophieSelbergScale

/-- A cutoff at the twelfth root scale, expressed without any auxiliary definitions. -/
theorem cutoff (N : ℕ) (hN : 1 ≤ N) : ∃ z : ℕ, 1 ≤ z ∧
    (z:ℝ)^6 ≤ Real.sqrt N ∧ (z:ℝ) ≤ Real.sqrt N ∧
    Real.log N ≤ 13*Real.log (z+1:ℝ) := by
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hNl : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  let E := Real.exp (Real.log (N:ℝ)/12)
  let z := ⌊E⌋₊
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hz : 1 ≤ z := (Nat.le_floor_iff hE.le).mpr (by simpa using hE1)
  have hzE : (z:ℝ) ≤ E := Nat.floor_le hE.le
  have hpow : E^12=(N:ℝ) := by
    dsimp [E]
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (12:ℝ)*(Real.log (N:ℝ)/12)=Real.log N by ring, Real.exp_log hNp]
  have hz6 : (z:ℝ)^6 ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = (z:ℝ)^12 := by ring
      _ ≤ E^12 := by gcongr
      _ = _ := hpow
  have hlog : Real.log N ≤ 13*Real.log (z+1:ℝ) := by
    have hlt : E < (z:ℝ)+1 := Nat.lt_floor_add_one E
    have hl := Real.log_lt_log hE hlt
    have hzp : 0 ≤ Real.log (z+1:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤z+1 by omega))
    change Real.log (Real.exp (Real.log (N:ℝ)/12)) < Real.log ((z:ℝ)+1) at hl
    rw [Real.log_exp] at hl
    linarith
  exact ⟨z,hz,hz6,(le_self_pow₀ (by exact_mod_cast hz) (by decide : 6≠0)).trans hz6,hlog⟩

end SophieSelbergScale
end


section
open Finset
namespace SelbergWindow

/-- Uniformly over interval origins, for every modulus cutoff. -/
theorem prime_interval (z : ℕ) (hz : 1 ≤ z) (M N : ℕ) :
    (((Ico M (M+N)).filter Nat.Prime).card:ℝ) ≤
      z + (N:ℝ)*2/Real.log (z+1:ℝ) + (z:ℝ)^6 :=
  prime_interval_of_orthogonal SelbergElementary.moebius_gcd_orthogonal z hz M N

/-- A coarse explicit version of the classical upper bound for primes in
short intervals. The starting point plays no role. -/
theorem prime_fraction (N : ℕ) (hN : 2 ≤ N) (M : ℕ) :
    (((Ico M (M+N)).filter Nat.Prime).card:ℝ)/N ≤ 28/Real.log N := by
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hS : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hNp
  have hsq := Real.sq_sqrt hNp.le
  have hlogsmall : Real.log (N:ℝ) ≤ Real.sqrt N := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt N/2 by positivity)
    rw [Real.log_div hS.ne' (by norm_num),Real.log_sqrt hNp.le] at h
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  obtain ⟨z,hz,hz6,hzs,hlogs⟩ := SophieSelbergScale.cutoff N (by omega)
  have hZ : 0 < Real.log (z+1:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z+1 by omega))
  have hmain : (N:ℝ)*2/Real.log (z+1:ℝ) ≤ (N:ℝ)*26/Real.log N := by
    apply (div_le_div_iff₀ hZ hL).mpr
    nlinarith [mul_nonneg hNp.le (sub_nonneg.mpr hlogs)]
  have herr : 2*Real.sqrt (N:ℝ)/N ≤ 2/Real.log N := by
    apply (div_le_div_iff₀ hNp hL).mpr
    nlinarith [mul_nonneg hS.le (sub_nonneg.mpr hlogsmall)]
  calc
    _ ≤ ((z:ℝ)+(N:ℝ)*2/Real.log (z+1:ℝ)+(z:ℝ)^6)/N :=
      div_le_div_of_nonneg_right (prime_interval z hz M N) hNp.le
    _ ≤ (2*Real.sqrt (N:ℝ)+(N:ℝ)*26/Real.log N)/N :=
      div_le_div_of_nonneg_right (by linarith) hNp.le
    _ = 2*Real.sqrt (N:ℝ)/N+26/Real.log N := by field_simp
    _ ≤ 2/Real.log (N:ℝ)+26/Real.log N := by linarith
    _ = 28/Real.log (N:ℝ) := by ring

end SelbergWindow
end


section
open Filter Finset Classical
open scoped Topology Asymptotics
namespace SophieSelbergSharp

lemma shifted_count_le (c M N : ℕ) :
    ((Ico M (M+N)).filter (fun n => (n+c).Prime)).card ≤
      ((Ico (M+c) (M+c+N)).filter Nat.Prime).card := by
  apply card_le_card_of_injOn (fun n => n+c)
  · intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨by simp only [mem_Ico] at *; omega,hp⟩
  · intro a ha b hb hab
    exact Nat.add_right_cancel hab


/-- The estimate holds for every finite set of additive shifts and interval length at least two. -/
theorem shifts (N : ℕ) (hN : 2 ≤ N) (M : ℕ) (S : Finset ℕ) :
    (((Ico M (M+N)).filter (fun n => ∃t∈S,(n+t).Prime)).card:ℝ)/N ≤
      28*(S.card:ℝ)/Real.log N := by
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp := SelbergWindow.prime_fraction N hN
  let A := fun t => (Ico M (M+N)).filter (fun n => (n+t).Prime)
  have sub : (Ico M (M+N)).filter (fun n => ∃t∈S,(n+t).Prime) ⊆ S.biUnion A := by
    intro n hn
    obtain ⟨hi,t,ht,hp⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hi,hp⟩⟩
  have hc : (((Ico M (M+N)).filter (fun n => ∃t∈S,(n+t).Prime)).card:ℝ) ≤
      ∑ t∈S,((A t).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have ht (t : ℕ) : ((A t).card:ℝ)/N ≤ 28/Real.log N := by
    have h : ((A t).card:ℝ) ≤ (((Ico (M+t) (M+t+N)).filter Nat.Prime).card:ℝ) := by
      exact_mod_cast shifted_count_le t M N
    exact (div_le_div_of_nonneg_right h hNp.le).trans (hp (M+t))
  calc
    _ ≤ (∑t∈S,((A t).card:ℝ))/N := div_le_div_of_nonneg_right hc hNp.le
    _ = ∑t∈S,((A t).card:ℝ)/N := by rw [sum_div]
    _ ≤ ∑t∈S,28/Real.log N := sum_le_sum (fun t ht' => ht t)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

/-- Explicit coverage for the actual prefix sums, uniformly over the interval. -/
theorem pe_fraction (N : ℕ) (hN : 2 ≤ N) (M K : ℕ) :
    (((Ico M (M+N)).filter (fun n => ∃ k, 0 < k ∧ k ≤ K ∧
      (n+∑i∈range k,OMA.S_oeis_a066818.sg i).Prime)).card:ℝ)/N ≤
        28*(K:ℝ)/Real.log N := by
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  let S := (Icc 1 (K)).image (fun k => ∑i∈range k,OMA.S_oeis_a066818.sg i)
  have heq : (Ico M (M+N)).filter (fun n => ∃k,0<k ∧ k≤K ∧
      (n+∑i∈range k,OMA.S_oeis_a066818.sg i).Prime) =
      (Ico M (M+N)).filter (fun n => ∃t∈S,(n+t).Prime) := by
    ext n
    simp only [mem_filter,S,mem_image,mem_Icc]
    constructor
    · rintro ⟨hn,k,hk,hb,hp⟩
      exact ⟨hn,_,⟨k,⟨hk,hb⟩,rfl⟩,hp⟩
    · rintro ⟨hn,t,⟨k,⟨hk,hb⟩,rfl⟩,hp⟩
      exact ⟨hn,k,hk,hb,hp⟩
  have hc : S.card ≤ K := card_image_le.trans (by simp)
  rw [heq]
  calc
    _ ≤ 28*(S.card:ℝ)/Real.log N := shifts N hN M S
    _ ≤ 28*(K:ℝ)/Real.log N := by gcongr

/-- Covering half of any interval requires at least log(N)/56 prefix lengths. -/
theorem half_coverage (N : ℕ) (hN : 2 ≤ N) (M K : ℕ)
    (h : (1/2:ℝ) ≤ (((Ico M (M+N)).filter (fun n => ∃ k, 0 < k ∧ k ≤ K ∧
      (n+∑i∈range k,OMA.S_oeis_a066818.sg i).Prime)).card:ℝ)/N) :
    Real.log N ≤ 56*(K:ℝ) := by
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hb := (le_div_iff₀ hlog).mp (h.trans (pe_fraction N hN M K))
  linarith

/-- A sublogarithmic prefix bound succeeds on a vanishing proportion of
inputs, uniformly over the position of the interval. -/
theorem pe_littleO (K : ℕ → ℕ)
    (hK : (fun N : ℕ => (K N:ℝ)) =o[atTop] (fun N => Real.log (N:ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (((Ico M (M+N)).filter (fun n => ∃k, 0<k ∧ k≤K N ∧
        (n+∑i∈range k,OMA.S_oeis_a066818.sg i).Prime)).card:ℝ)/N < ε := by
  intro ε hε
  have he := (hK.tendsto_div_nhds_zero.const_mul 28).eventually_lt_const (by simpa using hε)
  filter_upwards [eventually_ge_atTop 2,he] with N hN he
  intro M
  exact (pe_fraction N hN M (K N)).trans_lt (by simpa only [mul_div_assoc] using he)

lemma sqrt_log_ratio : Tendsto (fun N : ℕ =>
    (⌊Real.sqrt (Real.log (N:ℝ))⌋₊:ℝ)/Real.log N) atTop (𝓝 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ => 1/Real.sqrt (Real.log (N:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hL)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hL.eventually_gt_atTop 0] with N hN
    exact div_nonneg (by positivity) hN.le
  · filter_upwards [hL.eventually_gt_atTop 0] with N hN
    calc
      _ ≤ Real.sqrt (Real.log (N:ℝ))/Real.log N :=
        div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) hN.le
      _ = 1/Real.sqrt (Real.log (N:ℝ)) := by
        have hs := Real.sq_sqrt hN.le
        have hp := Real.sqrt_pos.mpr hN
        field_simp
        nlinarith

lemma sqrt_log_littleO : (fun N : ℕ => (⌊Real.sqrt (Real.log (N:ℝ))⌋₊:ℝ))
    =o[atTop] (fun N => Real.log (N:ℝ)) := by
  apply Asymptotics.isLittleO_of_tendsto' ?_ sqrt_log_ratio
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0] with N hN
  exact fun h => (hN.ne' h).elim

lemma sqrt_log_atTop : Tendsto (fun N : ℕ => ⌊Real.sqrt (Real.log (N:ℝ))⌋₊) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [(Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_ge_atTop (B:ℝ)] with N hN
  exact (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hN

theorem pe_sqrt : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (((Ico M (M+N)).filter (fun n => ∃k,0<k ∧
        k≤⌊Real.sqrt (Real.log (N:ℝ))⌋₊ ∧
        (n+∑i∈range k,OMA.S_oeis_a066818.sg i).Prime)).card:ℝ)/N < ε :=
  pe_littleO _ sqrt_log_littleO

end SophieSelbergSharp
end


section
open Filter Finset Classical
open scoped Topology
namespace SophieGermainDensity

/-- Prime inputs are uniformly scarce, independently of the interval's origin. -/
theorem prime_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (((Ico M (M+N)).filter Nat.Prime).card : ℝ)/N < ε := by
  have ht : Tendsto (fun N : ℕ => (28 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hε)] with N hN hlt
  intro M
  exact (SelbergWindow.prime_fraction N hN M).trans_lt hlt

lemma shifted_count_le (c M N : ℕ) :
    ((Ico M (M+N)).filter (fun n => (n+c).Prime)).card ≤
      ((Ico (M+c) (M+c+N)).filter Nat.Prime).card :=
  SophieSelbergSharp.shifted_count_le c M N

/-- A finite family of fixed additive prime tests has upper Banach density zero. -/
theorem finite_shifts_uniform (S : Finset ℕ) (c : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (((Ico M (M+N)).filter (fun n => ∃ k ∈ S, (n+c k).Prime)).card : ℝ)/N < ε := by
  classical
  have hδ : 0 < ε / (S.card+1:ℝ) := div_pos hε (by positivity)
  filter_upwards [prime_uniform hδ,eventually_ge_atTop 1] with N hN hn
  intro M
  let A := fun k => (Ico M (M+N)).filter (fun n => (n+c k).Prime)
  have sub : (Ico M (M+N)).filter (fun n => ∃ k ∈ S, (n+c k).Prime) ⊆ S.biUnion A := by
    intro n hn
    obtain ⟨hi,k,hk,hp⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hi,hp⟩⟩
  have hc : (((Ico M (M+N)).filter (fun n => ∃ k ∈ S, (n+c k).Prime)).card : ℝ) ≤
      ∑ k ∈ S, ((A k).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have hbound (k : ℕ) : ((A k).card : ℝ)/N ≤ ε/(S.card+1:ℝ) := by
    have hh : ((A k).card : ℝ) ≤ (((Ico (M+c k) (M+c k+N)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast shifted_count_le (c k) M N
    exact (div_le_div_of_nonneg_right hh (by positivity)).trans (hN (M+c k)).le
  calc
    _ ≤ (∑ k ∈ S, ((A k).card : ℝ))/N := div_le_div_of_nonneg_right hc (by positivity)
    _ = ∑ k ∈ S, ((A k).card : ℝ)/N := by rw [sum_div]
    _ ≤ ∑ k ∈ S, ε/(S.card+1:ℝ) := sum_le_sum (fun k hk => hbound k)
    _ < ε := by simp only [sum_const, nsmul_eq_mul]; nlinarith [div_mul_cancel₀ ε (by positivity : (S.card+1:ℝ)≠0)]

/-- The actual bounded defining-witness condition of A066818, uniformly on translated intervals. -/
theorem bounded_witness_uniform (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (((Ico M (M+N)).filter (fun n => ∃ k, 0 < k ∧ k ≤ K ∧
        (n + ∑ i ∈ range k, OMA.S_oeis_a066818.sg i).Prime)).card : ℝ)/N < ε := by
  simpa only [mem_Icc, exists_prop, Nat.succ_le_iff, and_assoc] using
    finite_shifts_uniform (Icc 1 K) (fun k => ∑ i ∈ range k, OMA.S_oeis_a066818.sg i) hε

/-- For any witness selector, only its positive bounded values are covered; a zero fallback
is not silently treated as an actual witness. -/
theorem positive_selector_uniform (w : ℕ → ℕ)
    (hw : ∀ n, 0 < w n → (n + ∑ i ∈ range (w n), OMA.S_oeis_a066818.sg i).Prime)
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (((Ico M (M+N)).filter (fun n => 0 < w n ∧ w n ≤ K)).card : ℝ)/N < ε := by
  filter_upwards [bounded_witness_uniform K hε] with N hN
  intro M
  apply lt_of_le_of_lt ?_ (hN M)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show (Ico M (M+N)).filter (fun n => 0 < w n ∧ w n ≤ K) ⊆
    (Ico M (M+N)).filter (fun n => ∃ k, 0 < k ∧ k ≤ K ∧
      (n + ∑ i ∈ range k, OMA.S_oeis_a066818.sg i).Prime) by
    intro n hn
    obtain ⟨hi,hpos,hK⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,w n,hpos,hK,hw n hpos⟩)

end SophieGermainDensity
end
