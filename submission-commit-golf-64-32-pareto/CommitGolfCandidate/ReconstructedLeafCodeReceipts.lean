import CommitGolfCandidate.ReconstructedLeafCode

namespace CommitGolfCandidate.Reconstruction.LeafCode

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
-- Sequential elaboration: one thread per kernel-checked receipt would exceed the
-- verifier's 512-task limit when this file builds beside another receipt battery.
set_option Elab.async false

private theorem chunkA0_16 : within goodA 0 16 = true := by decide +kernel
private theorem chunkA16_16 : within goodA 16 16 = true := by decide +kernel
private theorem chunkA0_32 : within goodA 0 32 = true := joinChunks goodA 0 16 16 chunkA0_16 chunkA16_16
private theorem chunkA32_16 : within goodA 32 16 = true := by decide +kernel
private theorem chunkA48_16 : within goodA 48 16 = true := by decide +kernel
private theorem chunkA32_32 : within goodA 32 32 = true := joinChunks goodA 32 16 16 chunkA32_16 chunkA48_16
private theorem chunkA0_64 : within goodA 0 64 = true := joinChunks goodA 0 32 32 chunkA0_32 chunkA32_32
private theorem chunkA64_16 : within goodA 64 16 = true := by decide +kernel
private theorem chunkA80_16 : within goodA 80 16 = true := by decide +kernel
private theorem chunkA64_32 : within goodA 64 32 = true := joinChunks goodA 64 16 16 chunkA64_16 chunkA80_16
private theorem chunkA96_16 : within goodA 96 16 = true := by decide +kernel
private theorem chunkA112_16 : within goodA 112 16 = true := by decide +kernel
private theorem chunkA96_32 : within goodA 96 32 = true := joinChunks goodA 96 16 16 chunkA96_16 chunkA112_16
private theorem chunkA64_64 : within goodA 64 64 = true := joinChunks goodA 64 32 32 chunkA64_32 chunkA96_32
private theorem chunkA0_128 : within goodA 0 128 = true := joinChunks goodA 0 64 64 chunkA0_64 chunkA64_64
private theorem chunkA128_16 : within goodA 128 16 = true := by decide +kernel
private theorem chunkA144_16 : within goodA 144 16 = true := by decide +kernel
private theorem chunkA128_32 : within goodA 128 32 = true := joinChunks goodA 128 16 16 chunkA128_16 chunkA144_16
private theorem chunkA160_16 : within goodA 160 16 = true := by decide +kernel
private theorem chunkA176_16 : within goodA 176 16 = true := by decide +kernel
private theorem chunkA160_32 : within goodA 160 32 = true := joinChunks goodA 160 16 16 chunkA160_16 chunkA176_16
private theorem chunkA128_64 : within goodA 128 64 = true := joinChunks goodA 128 32 32 chunkA128_32 chunkA160_32
private theorem chunkA192_16 : within goodA 192 16 = true := by decide +kernel
private theorem chunkA208_16 : within goodA 208 16 = true := by decide +kernel
private theorem chunkA192_32 : within goodA 192 32 = true := joinChunks goodA 192 16 16 chunkA192_16 chunkA208_16
private theorem chunkA224_16 : within goodA 224 16 = true := by decide +kernel
private theorem chunkA240_16 : within goodA 240 16 = true := by decide +kernel
private theorem chunkA224_32 : within goodA 224 32 = true := joinChunks goodA 224 16 16 chunkA224_16 chunkA240_16
private theorem chunkA192_64 : within goodA 192 64 = true := joinChunks goodA 192 32 32 chunkA192_32 chunkA224_32
private theorem chunkA128_128 : within goodA 128 128 = true := joinChunks goodA 128 64 64 chunkA128_64 chunkA192_64
private theorem chunkA0_256 : within goodA 0 256 = true := joinChunks goodA 0 128 128 chunkA0_128 chunkA128_128
private theorem chunkA256_16 : within goodA 256 16 = true := by decide +kernel
private theorem chunkA272_16 : within goodA 272 16 = true := by decide +kernel
private theorem chunkA256_32 : within goodA 256 32 = true := joinChunks goodA 256 16 16 chunkA256_16 chunkA272_16
private theorem chunkA288_16 : within goodA 288 16 = true := by decide +kernel
private theorem chunkA304_16 : within goodA 304 16 = true := by decide +kernel
private theorem chunkA288_32 : within goodA 288 32 = true := joinChunks goodA 288 16 16 chunkA288_16 chunkA304_16
private theorem chunkA256_64 : within goodA 256 64 = true := joinChunks goodA 256 32 32 chunkA256_32 chunkA288_32
private theorem chunkA320_16 : within goodA 320 16 = true := by decide +kernel
private theorem chunkA336_16 : within goodA 336 16 = true := by decide +kernel
private theorem chunkA320_32 : within goodA 320 32 = true := joinChunks goodA 320 16 16 chunkA320_16 chunkA336_16
private theorem chunkA352_16 : within goodA 352 16 = true := by decide +kernel
private theorem chunkA368_16 : within goodA 368 16 = true := by decide +kernel
private theorem chunkA352_32 : within goodA 352 32 = true := joinChunks goodA 352 16 16 chunkA352_16 chunkA368_16
private theorem chunkA320_64 : within goodA 320 64 = true := joinChunks goodA 320 32 32 chunkA320_32 chunkA352_32
private theorem chunkA256_128 : within goodA 256 128 = true := joinChunks goodA 256 64 64 chunkA256_64 chunkA320_64
private theorem chunkA384_16 : within goodA 384 16 = true := by decide +kernel
private theorem chunkA400_16 : within goodA 400 16 = true := by decide +kernel
private theorem chunkA384_32 : within goodA 384 32 = true := joinChunks goodA 384 16 16 chunkA384_16 chunkA400_16
private theorem chunkA416_16 : within goodA 416 16 = true := by decide +kernel
private theorem chunkA432_16 : within goodA 432 16 = true := by decide +kernel
private theorem chunkA416_32 : within goodA 416 32 = true := joinChunks goodA 416 16 16 chunkA416_16 chunkA432_16
private theorem chunkA384_64 : within goodA 384 64 = true := joinChunks goodA 384 32 32 chunkA384_32 chunkA416_32
private theorem chunkA448_16 : within goodA 448 16 = true := by decide +kernel
private theorem chunkA464_16 : within goodA 464 16 = true := by decide +kernel
private theorem chunkA448_32 : within goodA 448 32 = true := joinChunks goodA 448 16 16 chunkA448_16 chunkA464_16
private theorem chunkA480_16 : within goodA 480 16 = true := by decide +kernel
private theorem chunkA496_16 : within goodA 496 16 = true := by decide +kernel
private theorem chunkA480_32 : within goodA 480 32 = true := joinChunks goodA 480 16 16 chunkA480_16 chunkA496_16
private theorem chunkA448_64 : within goodA 448 64 = true := joinChunks goodA 448 32 32 chunkA448_32 chunkA480_32
private theorem chunkA384_128 : within goodA 384 128 = true := joinChunks goodA 384 64 64 chunkA384_64 chunkA448_64
private theorem chunkA256_256 : within goodA 256 256 = true := joinChunks goodA 256 128 128 chunkA256_128 chunkA384_128
private theorem chunkA0_512 : within goodA 0 512 = true := joinChunks goodA 0 256 256 chunkA0_256 chunkA256_256
private theorem chunkA512_16 : within goodA 512 16 = true := by decide +kernel
private theorem chunkA528_16 : within goodA 528 16 = true := by decide +kernel
private theorem chunkA512_32 : within goodA 512 32 = true := joinChunks goodA 512 16 16 chunkA512_16 chunkA528_16
private theorem chunkA544_16 : within goodA 544 16 = true := by decide +kernel
private theorem chunkA560_16 : within goodA 560 16 = true := by decide +kernel
private theorem chunkA544_32 : within goodA 544 32 = true := joinChunks goodA 544 16 16 chunkA544_16 chunkA560_16
private theorem chunkA512_64 : within goodA 512 64 = true := joinChunks goodA 512 32 32 chunkA512_32 chunkA544_32
private theorem chunkA576_16 : within goodA 576 16 = true := by decide +kernel
private theorem chunkA592_16 : within goodA 592 16 = true := by decide +kernel
private theorem chunkA576_32 : within goodA 576 32 = true := joinChunks goodA 576 16 16 chunkA576_16 chunkA592_16
private theorem chunkA608_16 : within goodA 608 16 = true := by decide +kernel
private theorem chunkA624_16 : within goodA 624 16 = true := by decide +kernel
private theorem chunkA608_32 : within goodA 608 32 = true := joinChunks goodA 608 16 16 chunkA608_16 chunkA624_16
private theorem chunkA576_64 : within goodA 576 64 = true := joinChunks goodA 576 32 32 chunkA576_32 chunkA608_32
private theorem chunkA512_128 : within goodA 512 128 = true := joinChunks goodA 512 64 64 chunkA512_64 chunkA576_64
private theorem chunkA640_16 : within goodA 640 16 = true := by decide +kernel
private theorem chunkA656_16 : within goodA 656 16 = true := by decide +kernel
private theorem chunkA640_32 : within goodA 640 32 = true := joinChunks goodA 640 16 16 chunkA640_16 chunkA656_16
private theorem chunkA672_16 : within goodA 672 16 = true := by decide +kernel
private theorem chunkA688_16 : within goodA 688 16 = true := by decide +kernel
private theorem chunkA672_32 : within goodA 672 32 = true := joinChunks goodA 672 16 16 chunkA672_16 chunkA688_16
private theorem chunkA640_64 : within goodA 640 64 = true := joinChunks goodA 640 32 32 chunkA640_32 chunkA672_32
private theorem chunkA704_16 : within goodA 704 16 = true := by decide +kernel
private theorem chunkA720_16 : within goodA 720 16 = true := by decide +kernel
private theorem chunkA704_32 : within goodA 704 32 = true := joinChunks goodA 704 16 16 chunkA704_16 chunkA720_16
private theorem chunkA736_16 : within goodA 736 16 = true := by decide +kernel
private theorem chunkA752_16 : within goodA 752 16 = true := by decide +kernel
private theorem chunkA736_32 : within goodA 736 32 = true := joinChunks goodA 736 16 16 chunkA736_16 chunkA752_16
private theorem chunkA704_64 : within goodA 704 64 = true := joinChunks goodA 704 32 32 chunkA704_32 chunkA736_32
private theorem chunkA640_128 : within goodA 640 128 = true := joinChunks goodA 640 64 64 chunkA640_64 chunkA704_64
private theorem chunkA512_256 : within goodA 512 256 = true := joinChunks goodA 512 128 128 chunkA512_128 chunkA640_128
private theorem chunkA768_16 : within goodA 768 16 = true := by decide +kernel
private theorem chunkA784_16 : within goodA 784 16 = true := by decide +kernel
private theorem chunkA768_32 : within goodA 768 32 = true := joinChunks goodA 768 16 16 chunkA768_16 chunkA784_16
private theorem chunkA800_16 : within goodA 800 16 = true := by decide +kernel
private theorem chunkA816_16 : within goodA 816 16 = true := by decide +kernel
private theorem chunkA800_32 : within goodA 800 32 = true := joinChunks goodA 800 16 16 chunkA800_16 chunkA816_16
private theorem chunkA768_64 : within goodA 768 64 = true := joinChunks goodA 768 32 32 chunkA768_32 chunkA800_32
private theorem chunkA832_16 : within goodA 832 16 = true := by decide +kernel
private theorem chunkA848_16 : within goodA 848 16 = true := by decide +kernel
private theorem chunkA832_32 : within goodA 832 32 = true := joinChunks goodA 832 16 16 chunkA832_16 chunkA848_16
private theorem chunkA864_16 : within goodA 864 16 = true := by decide +kernel
private theorem chunkA880_16 : within goodA 880 16 = true := by decide +kernel
private theorem chunkA864_32 : within goodA 864 32 = true := joinChunks goodA 864 16 16 chunkA864_16 chunkA880_16
private theorem chunkA832_64 : within goodA 832 64 = true := joinChunks goodA 832 32 32 chunkA832_32 chunkA864_32
private theorem chunkA768_128 : within goodA 768 128 = true := joinChunks goodA 768 64 64 chunkA768_64 chunkA832_64
private theorem chunkA896_16 : within goodA 896 16 = true := by decide +kernel
private theorem chunkA912_16 : within goodA 912 16 = true := by decide +kernel
private theorem chunkA896_32 : within goodA 896 32 = true := joinChunks goodA 896 16 16 chunkA896_16 chunkA912_16
private theorem chunkA928_16 : within goodA 928 16 = true := by decide +kernel
private theorem chunkA944_16 : within goodA 944 16 = true := by decide +kernel
private theorem chunkA928_32 : within goodA 928 32 = true := joinChunks goodA 928 16 16 chunkA928_16 chunkA944_16
private theorem chunkA896_64 : within goodA 896 64 = true := joinChunks goodA 896 32 32 chunkA896_32 chunkA928_32
private theorem chunkA960_16 : within goodA 960 16 = true := by decide +kernel
private theorem chunkA976_16 : within goodA 976 16 = true := by decide +kernel
private theorem chunkA960_32 : within goodA 960 32 = true := joinChunks goodA 960 16 16 chunkA960_16 chunkA976_16
private theorem chunkA992_16 : within goodA 992 16 = true := by decide +kernel
private theorem chunkA1008_16 : within goodA 1008 16 = true := by decide +kernel
private theorem chunkA992_32 : within goodA 992 32 = true := joinChunks goodA 992 16 16 chunkA992_16 chunkA1008_16
private theorem chunkA960_64 : within goodA 960 64 = true := joinChunks goodA 960 32 32 chunkA960_32 chunkA992_32
private theorem chunkA896_128 : within goodA 896 128 = true := joinChunks goodA 896 64 64 chunkA896_64 chunkA960_64
private theorem chunkA768_256 : within goodA 768 256 = true := joinChunks goodA 768 128 128 chunkA768_128 chunkA896_128
private theorem chunkA512_512 : within goodA 512 512 = true := joinChunks goodA 512 256 256 chunkA512_256 chunkA768_256
private theorem chunkA0_1024 : within goodA 0 1024 = true := joinChunks goodA 0 512 512 chunkA0_512 chunkA512_512
private theorem chunkA1024_16 : within goodA 1024 16 = true := by decide +kernel
private theorem chunkA1040_16 : within goodA 1040 16 = true := by decide +kernel
private theorem chunkA1024_32 : within goodA 1024 32 = true := joinChunks goodA 1024 16 16 chunkA1024_16 chunkA1040_16
private theorem chunkA1056_16 : within goodA 1056 16 = true := by decide +kernel
private theorem chunkA1072_16 : within goodA 1072 16 = true := by decide +kernel
private theorem chunkA1056_32 : within goodA 1056 32 = true := joinChunks goodA 1056 16 16 chunkA1056_16 chunkA1072_16
private theorem chunkA1024_64 : within goodA 1024 64 = true := joinChunks goodA 1024 32 32 chunkA1024_32 chunkA1056_32
private theorem chunkA1088_16 : within goodA 1088 16 = true := by decide +kernel
private theorem chunkA1104_16 : within goodA 1104 16 = true := by decide +kernel
private theorem chunkA1088_32 : within goodA 1088 32 = true := joinChunks goodA 1088 16 16 chunkA1088_16 chunkA1104_16
private theorem chunkA1120_16 : within goodA 1120 16 = true := by decide +kernel
private theorem chunkA1136_16 : within goodA 1136 16 = true := by decide +kernel
private theorem chunkA1120_32 : within goodA 1120 32 = true := joinChunks goodA 1120 16 16 chunkA1120_16 chunkA1136_16
private theorem chunkA1088_64 : within goodA 1088 64 = true := joinChunks goodA 1088 32 32 chunkA1088_32 chunkA1120_32
private theorem chunkA1024_128 : within goodA 1024 128 = true := joinChunks goodA 1024 64 64 chunkA1024_64 chunkA1088_64
private theorem chunkA1152_16 : within goodA 1152 16 = true := by decide +kernel
private theorem chunkA1168_16 : within goodA 1168 16 = true := by decide +kernel
private theorem chunkA1152_32 : within goodA 1152 32 = true := joinChunks goodA 1152 16 16 chunkA1152_16 chunkA1168_16
private theorem chunkA1184_16 : within goodA 1184 16 = true := by decide +kernel
private theorem chunkA1200_16 : within goodA 1200 16 = true := by decide +kernel
private theorem chunkA1184_32 : within goodA 1184 32 = true := joinChunks goodA 1184 16 16 chunkA1184_16 chunkA1200_16
private theorem chunkA1152_64 : within goodA 1152 64 = true := joinChunks goodA 1152 32 32 chunkA1152_32 chunkA1184_32
private theorem chunkA1216_16 : within goodA 1216 16 = true := by decide +kernel
private theorem chunkA1232_16 : within goodA 1232 16 = true := by decide +kernel
private theorem chunkA1216_32 : within goodA 1216 32 = true := joinChunks goodA 1216 16 16 chunkA1216_16 chunkA1232_16
private theorem chunkA1248_16 : within goodA 1248 16 = true := by decide +kernel
private theorem chunkA1264_16 : within goodA 1264 16 = true := by decide +kernel
private theorem chunkA1248_32 : within goodA 1248 32 = true := joinChunks goodA 1248 16 16 chunkA1248_16 chunkA1264_16
private theorem chunkA1216_64 : within goodA 1216 64 = true := joinChunks goodA 1216 32 32 chunkA1216_32 chunkA1248_32
private theorem chunkA1152_128 : within goodA 1152 128 = true := joinChunks goodA 1152 64 64 chunkA1152_64 chunkA1216_64
private theorem chunkA1024_256 : within goodA 1024 256 = true := joinChunks goodA 1024 128 128 chunkA1024_128 chunkA1152_128
private theorem chunkA1280_16 : within goodA 1280 16 = true := by decide +kernel
private theorem chunkA1296_16 : within goodA 1296 16 = true := by decide +kernel
private theorem chunkA1280_32 : within goodA 1280 32 = true := joinChunks goodA 1280 16 16 chunkA1280_16 chunkA1296_16
private theorem chunkA1312_16 : within goodA 1312 16 = true := by decide +kernel
private theorem chunkA1328_16 : within goodA 1328 16 = true := by decide +kernel
private theorem chunkA1312_32 : within goodA 1312 32 = true := joinChunks goodA 1312 16 16 chunkA1312_16 chunkA1328_16
private theorem chunkA1280_64 : within goodA 1280 64 = true := joinChunks goodA 1280 32 32 chunkA1280_32 chunkA1312_32
private theorem chunkA1344_16 : within goodA 1344 16 = true := by decide +kernel
private theorem chunkA1360_16 : within goodA 1360 16 = true := by decide +kernel
private theorem chunkA1344_32 : within goodA 1344 32 = true := joinChunks goodA 1344 16 16 chunkA1344_16 chunkA1360_16
private theorem chunkA1376_16 : within goodA 1376 16 = true := by decide +kernel
private theorem chunkA1392_16 : within goodA 1392 16 = true := by decide +kernel
private theorem chunkA1376_32 : within goodA 1376 32 = true := joinChunks goodA 1376 16 16 chunkA1376_16 chunkA1392_16
private theorem chunkA1344_64 : within goodA 1344 64 = true := joinChunks goodA 1344 32 32 chunkA1344_32 chunkA1376_32
private theorem chunkA1280_128 : within goodA 1280 128 = true := joinChunks goodA 1280 64 64 chunkA1280_64 chunkA1344_64
private theorem chunkA1408_16 : within goodA 1408 16 = true := by decide +kernel
private theorem chunkA1424_16 : within goodA 1424 16 = true := by decide +kernel
private theorem chunkA1408_32 : within goodA 1408 32 = true := joinChunks goodA 1408 16 16 chunkA1408_16 chunkA1424_16
private theorem chunkA1440_16 : within goodA 1440 16 = true := by decide +kernel
private theorem chunkA1456_16 : within goodA 1456 16 = true := by decide +kernel
private theorem chunkA1440_32 : within goodA 1440 32 = true := joinChunks goodA 1440 16 16 chunkA1440_16 chunkA1456_16
private theorem chunkA1408_64 : within goodA 1408 64 = true := joinChunks goodA 1408 32 32 chunkA1408_32 chunkA1440_32
private theorem chunkA1472_16 : within goodA 1472 16 = true := by decide +kernel
private theorem chunkA1488_16 : within goodA 1488 16 = true := by decide +kernel
private theorem chunkA1472_32 : within goodA 1472 32 = true := joinChunks goodA 1472 16 16 chunkA1472_16 chunkA1488_16
private theorem chunkA1504_16 : within goodA 1504 16 = true := by decide +kernel
private theorem chunkA1520_16 : within goodA 1520 16 = true := by decide +kernel
private theorem chunkA1504_32 : within goodA 1504 32 = true := joinChunks goodA 1504 16 16 chunkA1504_16 chunkA1520_16
private theorem chunkA1472_64 : within goodA 1472 64 = true := joinChunks goodA 1472 32 32 chunkA1472_32 chunkA1504_32
private theorem chunkA1408_128 : within goodA 1408 128 = true := joinChunks goodA 1408 64 64 chunkA1408_64 chunkA1472_64
private theorem chunkA1280_256 : within goodA 1280 256 = true := joinChunks goodA 1280 128 128 chunkA1280_128 chunkA1408_128
private theorem chunkA1024_512 : within goodA 1024 512 = true := joinChunks goodA 1024 256 256 chunkA1024_256 chunkA1280_256
private theorem chunkA1536_16 : within goodA 1536 16 = true := by decide +kernel
private theorem chunkA1552_16 : within goodA 1552 16 = true := by decide +kernel
private theorem chunkA1536_32 : within goodA 1536 32 = true := joinChunks goodA 1536 16 16 chunkA1536_16 chunkA1552_16
private theorem chunkA1568_16 : within goodA 1568 16 = true := by decide +kernel
private theorem chunkA1584_16 : within goodA 1584 16 = true := by decide +kernel
private theorem chunkA1568_32 : within goodA 1568 32 = true := joinChunks goodA 1568 16 16 chunkA1568_16 chunkA1584_16
private theorem chunkA1536_64 : within goodA 1536 64 = true := joinChunks goodA 1536 32 32 chunkA1536_32 chunkA1568_32
private theorem chunkA1600_16 : within goodA 1600 16 = true := by decide +kernel
private theorem chunkA1616_16 : within goodA 1616 16 = true := by decide +kernel
private theorem chunkA1600_32 : within goodA 1600 32 = true := joinChunks goodA 1600 16 16 chunkA1600_16 chunkA1616_16
private theorem chunkA1632_16 : within goodA 1632 16 = true := by decide +kernel
private theorem chunkA1648_16 : within goodA 1648 16 = true := by decide +kernel
private theorem chunkA1632_32 : within goodA 1632 32 = true := joinChunks goodA 1632 16 16 chunkA1632_16 chunkA1648_16
private theorem chunkA1600_64 : within goodA 1600 64 = true := joinChunks goodA 1600 32 32 chunkA1600_32 chunkA1632_32
private theorem chunkA1536_128 : within goodA 1536 128 = true := joinChunks goodA 1536 64 64 chunkA1536_64 chunkA1600_64
private theorem chunkA1664_16 : within goodA 1664 16 = true := by decide +kernel
private theorem chunkA1680_16 : within goodA 1680 16 = true := by decide +kernel
private theorem chunkA1664_32 : within goodA 1664 32 = true := joinChunks goodA 1664 16 16 chunkA1664_16 chunkA1680_16
private theorem chunkA1696_16 : within goodA 1696 16 = true := by decide +kernel
private theorem chunkA1712_16 : within goodA 1712 16 = true := by decide +kernel
private theorem chunkA1696_32 : within goodA 1696 32 = true := joinChunks goodA 1696 16 16 chunkA1696_16 chunkA1712_16
private theorem chunkA1664_64 : within goodA 1664 64 = true := joinChunks goodA 1664 32 32 chunkA1664_32 chunkA1696_32
private theorem chunkA1728_16 : within goodA 1728 16 = true := by decide +kernel
private theorem chunkA1744_16 : within goodA 1744 16 = true := by decide +kernel
private theorem chunkA1728_32 : within goodA 1728 32 = true := joinChunks goodA 1728 16 16 chunkA1728_16 chunkA1744_16
private theorem chunkA1760_16 : within goodA 1760 16 = true := by decide +kernel
private theorem chunkA1776_16 : within goodA 1776 16 = true := by decide +kernel
private theorem chunkA1760_32 : within goodA 1760 32 = true := joinChunks goodA 1760 16 16 chunkA1760_16 chunkA1776_16
private theorem chunkA1728_64 : within goodA 1728 64 = true := joinChunks goodA 1728 32 32 chunkA1728_32 chunkA1760_32
private theorem chunkA1664_128 : within goodA 1664 128 = true := joinChunks goodA 1664 64 64 chunkA1664_64 chunkA1728_64
private theorem chunkA1536_256 : within goodA 1536 256 = true := joinChunks goodA 1536 128 128 chunkA1536_128 chunkA1664_128
private theorem chunkA1792_16 : within goodA 1792 16 = true := by decide +kernel
private theorem chunkA1808_16 : within goodA 1808 16 = true := by decide +kernel
private theorem chunkA1792_32 : within goodA 1792 32 = true := joinChunks goodA 1792 16 16 chunkA1792_16 chunkA1808_16
private theorem chunkA1824_16 : within goodA 1824 16 = true := by decide +kernel
private theorem chunkA1840_16 : within goodA 1840 16 = true := by decide +kernel
private theorem chunkA1824_32 : within goodA 1824 32 = true := joinChunks goodA 1824 16 16 chunkA1824_16 chunkA1840_16
private theorem chunkA1792_64 : within goodA 1792 64 = true := joinChunks goodA 1792 32 32 chunkA1792_32 chunkA1824_32
private theorem chunkA1856_16 : within goodA 1856 16 = true := by decide +kernel
private theorem chunkA1872_16 : within goodA 1872 16 = true := by decide +kernel
private theorem chunkA1856_32 : within goodA 1856 32 = true := joinChunks goodA 1856 16 16 chunkA1856_16 chunkA1872_16
private theorem chunkA1888_16 : within goodA 1888 16 = true := by decide +kernel
private theorem chunkA1904_16 : within goodA 1904 16 = true := by decide +kernel
private theorem chunkA1888_32 : within goodA 1888 32 = true := joinChunks goodA 1888 16 16 chunkA1888_16 chunkA1904_16
private theorem chunkA1856_64 : within goodA 1856 64 = true := joinChunks goodA 1856 32 32 chunkA1856_32 chunkA1888_32
private theorem chunkA1792_128 : within goodA 1792 128 = true := joinChunks goodA 1792 64 64 chunkA1792_64 chunkA1856_64
private theorem chunkA1920_16 : within goodA 1920 16 = true := by decide +kernel
private theorem chunkA1936_16 : within goodA 1936 16 = true := by decide +kernel
private theorem chunkA1920_32 : within goodA 1920 32 = true := joinChunks goodA 1920 16 16 chunkA1920_16 chunkA1936_16
private theorem chunkA1952_16 : within goodA 1952 16 = true := by decide +kernel
private theorem chunkA1968_16 : within goodA 1968 16 = true := by decide +kernel
private theorem chunkA1952_32 : within goodA 1952 32 = true := joinChunks goodA 1952 16 16 chunkA1952_16 chunkA1968_16
private theorem chunkA1920_64 : within goodA 1920 64 = true := joinChunks goodA 1920 32 32 chunkA1920_32 chunkA1952_32
private theorem chunkA1984_16 : within goodA 1984 16 = true := by decide +kernel
private theorem chunkA2000_16 : within goodA 2000 16 = true := by decide +kernel
private theorem chunkA1984_32 : within goodA 1984 32 = true := joinChunks goodA 1984 16 16 chunkA1984_16 chunkA2000_16
private theorem chunkA2016_16 : within goodA 2016 16 = true := by decide +kernel
private theorem chunkA2032_16 : within goodA 2032 16 = true := by decide +kernel
private theorem chunkA2016_32 : within goodA 2016 32 = true := joinChunks goodA 2016 16 16 chunkA2016_16 chunkA2032_16
private theorem chunkA1984_64 : within goodA 1984 64 = true := joinChunks goodA 1984 32 32 chunkA1984_32 chunkA2016_32
private theorem chunkA1920_128 : within goodA 1920 128 = true := joinChunks goodA 1920 64 64 chunkA1920_64 chunkA1984_64
private theorem chunkA1792_256 : within goodA 1792 256 = true := joinChunks goodA 1792 128 128 chunkA1792_128 chunkA1920_128
private theorem chunkA1536_512 : within goodA 1536 512 = true := joinChunks goodA 1536 256 256 chunkA1536_256 chunkA1792_256
private theorem chunkA1024_1024 : within goodA 1024 1024 = true := joinChunks goodA 1024 512 512 chunkA1024_512 chunkA1536_512
private theorem chunkA0_2048 : within goodA 0 2048 = true := joinChunks goodA 0 1024 1024 chunkA0_1024 chunkA1024_1024

/-- Instruction-level agreement for all 2,048 phase A (two compressions) slots in every tile. -/
theorem phaseA_verified (slot : Fin 2048) : goodA slot.val = true :=
  by simpa only [Nat.zero_add] using insideChunk goodA 0 2048 slot.val chunkA0_2048 slot.isLt

private theorem chunkB0_16 : within goodB 0 16 = true := by decide +kernel
private theorem chunkB16_16 : within goodB 16 16 = true := by decide +kernel
private theorem chunkB0_32 : within goodB 0 32 = true := joinChunks goodB 0 16 16 chunkB0_16 chunkB16_16
private theorem chunkB32_16 : within goodB 32 16 = true := by decide +kernel
private theorem chunkB48_16 : within goodB 48 16 = true := by decide +kernel
private theorem chunkB32_32 : within goodB 32 32 = true := joinChunks goodB 32 16 16 chunkB32_16 chunkB48_16
private theorem chunkB0_64 : within goodB 0 64 = true := joinChunks goodB 0 32 32 chunkB0_32 chunkB32_32
private theorem chunkB64_16 : within goodB 64 16 = true := by decide +kernel
private theorem chunkB80_16 : within goodB 80 16 = true := by decide +kernel
private theorem chunkB64_32 : within goodB 64 32 = true := joinChunks goodB 64 16 16 chunkB64_16 chunkB80_16
private theorem chunkB96_16 : within goodB 96 16 = true := by decide +kernel
private theorem chunkB112_16 : within goodB 112 16 = true := by decide +kernel
private theorem chunkB96_32 : within goodB 96 32 = true := joinChunks goodB 96 16 16 chunkB96_16 chunkB112_16
private theorem chunkB64_64 : within goodB 64 64 = true := joinChunks goodB 64 32 32 chunkB64_32 chunkB96_32
private theorem chunkB0_128 : within goodB 0 128 = true := joinChunks goodB 0 64 64 chunkB0_64 chunkB64_64
private theorem chunkB128_16 : within goodB 128 16 = true := by decide +kernel
private theorem chunkB144_16 : within goodB 144 16 = true := by decide +kernel
private theorem chunkB128_32 : within goodB 128 32 = true := joinChunks goodB 128 16 16 chunkB128_16 chunkB144_16
private theorem chunkB160_16 : within goodB 160 16 = true := by decide +kernel
private theorem chunkB176_16 : within goodB 176 16 = true := by decide +kernel
private theorem chunkB160_32 : within goodB 160 32 = true := joinChunks goodB 160 16 16 chunkB160_16 chunkB176_16
private theorem chunkB128_64 : within goodB 128 64 = true := joinChunks goodB 128 32 32 chunkB128_32 chunkB160_32
private theorem chunkB192_16 : within goodB 192 16 = true := by decide +kernel
private theorem chunkB208_16 : within goodB 208 16 = true := by decide +kernel
private theorem chunkB192_32 : within goodB 192 32 = true := joinChunks goodB 192 16 16 chunkB192_16 chunkB208_16
private theorem chunkB224_16 : within goodB 224 16 = true := by decide +kernel
private theorem chunkB240_16 : within goodB 240 16 = true := by decide +kernel
private theorem chunkB224_32 : within goodB 224 32 = true := joinChunks goodB 224 16 16 chunkB224_16 chunkB240_16
private theorem chunkB192_64 : within goodB 192 64 = true := joinChunks goodB 192 32 32 chunkB192_32 chunkB224_32
private theorem chunkB128_128 : within goodB 128 128 = true := joinChunks goodB 128 64 64 chunkB128_64 chunkB192_64
private theorem chunkB0_256 : within goodB 0 256 = true := joinChunks goodB 0 128 128 chunkB0_128 chunkB128_128
private theorem chunkB256_16 : within goodB 256 16 = true := by decide +kernel
private theorem chunkB272_16 : within goodB 272 16 = true := by decide +kernel
private theorem chunkB256_32 : within goodB 256 32 = true := joinChunks goodB 256 16 16 chunkB256_16 chunkB272_16
private theorem chunkB288_16 : within goodB 288 16 = true := by decide +kernel
private theorem chunkB304_16 : within goodB 304 16 = true := by decide +kernel
private theorem chunkB288_32 : within goodB 288 32 = true := joinChunks goodB 288 16 16 chunkB288_16 chunkB304_16
private theorem chunkB256_64 : within goodB 256 64 = true := joinChunks goodB 256 32 32 chunkB256_32 chunkB288_32
private theorem chunkB320_16 : within goodB 320 16 = true := by decide +kernel
private theorem chunkB336_16 : within goodB 336 16 = true := by decide +kernel
private theorem chunkB320_32 : within goodB 320 32 = true := joinChunks goodB 320 16 16 chunkB320_16 chunkB336_16
private theorem chunkB352_16 : within goodB 352 16 = true := by decide +kernel
private theorem chunkB368_16 : within goodB 368 16 = true := by decide +kernel
private theorem chunkB352_32 : within goodB 352 32 = true := joinChunks goodB 352 16 16 chunkB352_16 chunkB368_16
private theorem chunkB320_64 : within goodB 320 64 = true := joinChunks goodB 320 32 32 chunkB320_32 chunkB352_32
private theorem chunkB256_128 : within goodB 256 128 = true := joinChunks goodB 256 64 64 chunkB256_64 chunkB320_64
private theorem chunkB384_16 : within goodB 384 16 = true := by decide +kernel
private theorem chunkB400_16 : within goodB 400 16 = true := by decide +kernel
private theorem chunkB384_32 : within goodB 384 32 = true := joinChunks goodB 384 16 16 chunkB384_16 chunkB400_16
private theorem chunkB416_16 : within goodB 416 16 = true := by decide +kernel
private theorem chunkB432_16 : within goodB 432 16 = true := by decide +kernel
private theorem chunkB416_32 : within goodB 416 32 = true := joinChunks goodB 416 16 16 chunkB416_16 chunkB432_16
private theorem chunkB384_64 : within goodB 384 64 = true := joinChunks goodB 384 32 32 chunkB384_32 chunkB416_32
private theorem chunkB448_16 : within goodB 448 16 = true := by decide +kernel
private theorem chunkB464_16 : within goodB 464 16 = true := by decide +kernel
private theorem chunkB448_32 : within goodB 448 32 = true := joinChunks goodB 448 16 16 chunkB448_16 chunkB464_16
private theorem chunkB480_16 : within goodB 480 16 = true := by decide +kernel
private theorem chunkB496_16 : within goodB 496 16 = true := by decide +kernel
private theorem chunkB480_32 : within goodB 480 32 = true := joinChunks goodB 480 16 16 chunkB480_16 chunkB496_16
private theorem chunkB448_64 : within goodB 448 64 = true := joinChunks goodB 448 32 32 chunkB448_32 chunkB480_32
private theorem chunkB384_128 : within goodB 384 128 = true := joinChunks goodB 384 64 64 chunkB384_64 chunkB448_64
private theorem chunkB256_256 : within goodB 256 256 = true := joinChunks goodB 256 128 128 chunkB256_128 chunkB384_128
private theorem chunkB0_512 : within goodB 0 512 = true := joinChunks goodB 0 256 256 chunkB0_256 chunkB256_256
private theorem chunkB512_16 : within goodB 512 16 = true := by decide +kernel
private theorem chunkB528_16 : within goodB 528 16 = true := by decide +kernel
private theorem chunkB512_32 : within goodB 512 32 = true := joinChunks goodB 512 16 16 chunkB512_16 chunkB528_16
private theorem chunkB544_16 : within goodB 544 16 = true := by decide +kernel
private theorem chunkB560_16 : within goodB 560 16 = true := by decide +kernel
private theorem chunkB544_32 : within goodB 544 32 = true := joinChunks goodB 544 16 16 chunkB544_16 chunkB560_16
private theorem chunkB512_64 : within goodB 512 64 = true := joinChunks goodB 512 32 32 chunkB512_32 chunkB544_32
private theorem chunkB576_16 : within goodB 576 16 = true := by decide +kernel
private theorem chunkB592_16 : within goodB 592 16 = true := by decide +kernel
private theorem chunkB576_32 : within goodB 576 32 = true := joinChunks goodB 576 16 16 chunkB576_16 chunkB592_16
private theorem chunkB608_16 : within goodB 608 16 = true := by decide +kernel
private theorem chunkB624_16 : within goodB 624 16 = true := by decide +kernel
private theorem chunkB608_32 : within goodB 608 32 = true := joinChunks goodB 608 16 16 chunkB608_16 chunkB624_16
private theorem chunkB576_64 : within goodB 576 64 = true := joinChunks goodB 576 32 32 chunkB576_32 chunkB608_32
private theorem chunkB512_128 : within goodB 512 128 = true := joinChunks goodB 512 64 64 chunkB512_64 chunkB576_64
private theorem chunkB640_16 : within goodB 640 16 = true := by decide +kernel
private theorem chunkB656_16 : within goodB 656 16 = true := by decide +kernel
private theorem chunkB640_32 : within goodB 640 32 = true := joinChunks goodB 640 16 16 chunkB640_16 chunkB656_16
private theorem chunkB672_16 : within goodB 672 16 = true := by decide +kernel
private theorem chunkB688_16 : within goodB 688 16 = true := by decide +kernel
private theorem chunkB672_32 : within goodB 672 32 = true := joinChunks goodB 672 16 16 chunkB672_16 chunkB688_16
private theorem chunkB640_64 : within goodB 640 64 = true := joinChunks goodB 640 32 32 chunkB640_32 chunkB672_32
private theorem chunkB704_16 : within goodB 704 16 = true := by decide +kernel
private theorem chunkB720_16 : within goodB 720 16 = true := by decide +kernel
private theorem chunkB704_32 : within goodB 704 32 = true := joinChunks goodB 704 16 16 chunkB704_16 chunkB720_16
private theorem chunkB736_16 : within goodB 736 16 = true := by decide +kernel
private theorem chunkB752_16 : within goodB 752 16 = true := by decide +kernel
private theorem chunkB736_32 : within goodB 736 32 = true := joinChunks goodB 736 16 16 chunkB736_16 chunkB752_16
private theorem chunkB704_64 : within goodB 704 64 = true := joinChunks goodB 704 32 32 chunkB704_32 chunkB736_32
private theorem chunkB640_128 : within goodB 640 128 = true := joinChunks goodB 640 64 64 chunkB640_64 chunkB704_64
private theorem chunkB512_256 : within goodB 512 256 = true := joinChunks goodB 512 128 128 chunkB512_128 chunkB640_128
private theorem chunkB768_16 : within goodB 768 16 = true := by decide +kernel
private theorem chunkB784_16 : within goodB 784 16 = true := by decide +kernel
private theorem chunkB768_32 : within goodB 768 32 = true := joinChunks goodB 768 16 16 chunkB768_16 chunkB784_16
private theorem chunkB800_16 : within goodB 800 16 = true := by decide +kernel
private theorem chunkB816_16 : within goodB 816 16 = true := by decide +kernel
private theorem chunkB800_32 : within goodB 800 32 = true := joinChunks goodB 800 16 16 chunkB800_16 chunkB816_16
private theorem chunkB768_64 : within goodB 768 64 = true := joinChunks goodB 768 32 32 chunkB768_32 chunkB800_32
private theorem chunkB832_16 : within goodB 832 16 = true := by decide +kernel
private theorem chunkB848_16 : within goodB 848 16 = true := by decide +kernel
private theorem chunkB832_32 : within goodB 832 32 = true := joinChunks goodB 832 16 16 chunkB832_16 chunkB848_16
private theorem chunkB864_16 : within goodB 864 16 = true := by decide +kernel
private theorem chunkB880_16 : within goodB 880 16 = true := by decide +kernel
private theorem chunkB864_32 : within goodB 864 32 = true := joinChunks goodB 864 16 16 chunkB864_16 chunkB880_16
private theorem chunkB832_64 : within goodB 832 64 = true := joinChunks goodB 832 32 32 chunkB832_32 chunkB864_32
private theorem chunkB768_128 : within goodB 768 128 = true := joinChunks goodB 768 64 64 chunkB768_64 chunkB832_64
private theorem chunkB896_16 : within goodB 896 16 = true := by decide +kernel
private theorem chunkB912_16 : within goodB 912 16 = true := by decide +kernel
private theorem chunkB896_32 : within goodB 896 32 = true := joinChunks goodB 896 16 16 chunkB896_16 chunkB912_16
private theorem chunkB928_16 : within goodB 928 16 = true := by decide +kernel
private theorem chunkB944_16 : within goodB 944 16 = true := by decide +kernel
private theorem chunkB928_32 : within goodB 928 32 = true := joinChunks goodB 928 16 16 chunkB928_16 chunkB944_16
private theorem chunkB896_64 : within goodB 896 64 = true := joinChunks goodB 896 32 32 chunkB896_32 chunkB928_32
private theorem chunkB960_16 : within goodB 960 16 = true := by decide +kernel
private theorem chunkB976_16 : within goodB 976 16 = true := by decide +kernel
private theorem chunkB960_32 : within goodB 960 32 = true := joinChunks goodB 960 16 16 chunkB960_16 chunkB976_16
private theorem chunkB992_16 : within goodB 992 16 = true := by decide +kernel
private theorem chunkB1008_16 : within goodB 1008 16 = true := by decide +kernel
private theorem chunkB992_32 : within goodB 992 32 = true := joinChunks goodB 992 16 16 chunkB992_16 chunkB1008_16
private theorem chunkB960_64 : within goodB 960 64 = true := joinChunks goodB 960 32 32 chunkB960_32 chunkB992_32
private theorem chunkB896_128 : within goodB 896 128 = true := joinChunks goodB 896 64 64 chunkB896_64 chunkB960_64
private theorem chunkB768_256 : within goodB 768 256 = true := joinChunks goodB 768 128 128 chunkB768_128 chunkB896_128
private theorem chunkB512_512 : within goodB 512 512 = true := joinChunks goodB 512 256 256 chunkB512_256 chunkB768_256
private theorem chunkB0_1024 : within goodB 0 1024 = true := joinChunks goodB 0 512 512 chunkB0_512 chunkB512_512
private theorem chunkB1024_16 : within goodB 1024 16 = true := by decide +kernel
private theorem chunkB1040_16 : within goodB 1040 16 = true := by decide +kernel
private theorem chunkB1024_32 : within goodB 1024 32 = true := joinChunks goodB 1024 16 16 chunkB1024_16 chunkB1040_16
private theorem chunkB1056_16 : within goodB 1056 16 = true := by decide +kernel
private theorem chunkB1072_16 : within goodB 1072 16 = true := by decide +kernel
private theorem chunkB1056_32 : within goodB 1056 32 = true := joinChunks goodB 1056 16 16 chunkB1056_16 chunkB1072_16
private theorem chunkB1024_64 : within goodB 1024 64 = true := joinChunks goodB 1024 32 32 chunkB1024_32 chunkB1056_32
private theorem chunkB1088_16 : within goodB 1088 16 = true := by decide +kernel
private theorem chunkB1104_16 : within goodB 1104 16 = true := by decide +kernel
private theorem chunkB1088_32 : within goodB 1088 32 = true := joinChunks goodB 1088 16 16 chunkB1088_16 chunkB1104_16
private theorem chunkB1120_16 : within goodB 1120 16 = true := by decide +kernel
private theorem chunkB1136_16 : within goodB 1136 16 = true := by decide +kernel
private theorem chunkB1120_32 : within goodB 1120 32 = true := joinChunks goodB 1120 16 16 chunkB1120_16 chunkB1136_16
private theorem chunkB1088_64 : within goodB 1088 64 = true := joinChunks goodB 1088 32 32 chunkB1088_32 chunkB1120_32
private theorem chunkB1024_128 : within goodB 1024 128 = true := joinChunks goodB 1024 64 64 chunkB1024_64 chunkB1088_64
private theorem chunkB1152_16 : within goodB 1152 16 = true := by decide +kernel
private theorem chunkB1168_16 : within goodB 1168 16 = true := by decide +kernel
private theorem chunkB1152_32 : within goodB 1152 32 = true := joinChunks goodB 1152 16 16 chunkB1152_16 chunkB1168_16
private theorem chunkB1184_16 : within goodB 1184 16 = true := by decide +kernel
private theorem chunkB1200_16 : within goodB 1200 16 = true := by decide +kernel
private theorem chunkB1184_32 : within goodB 1184 32 = true := joinChunks goodB 1184 16 16 chunkB1184_16 chunkB1200_16
private theorem chunkB1152_64 : within goodB 1152 64 = true := joinChunks goodB 1152 32 32 chunkB1152_32 chunkB1184_32
private theorem chunkB1216_16 : within goodB 1216 16 = true := by decide +kernel
private theorem chunkB1232_16 : within goodB 1232 16 = true := by decide +kernel
private theorem chunkB1216_32 : within goodB 1216 32 = true := joinChunks goodB 1216 16 16 chunkB1216_16 chunkB1232_16
private theorem chunkB1248_16 : within goodB 1248 16 = true := by decide +kernel
private theorem chunkB1264_16 : within goodB 1264 16 = true := by decide +kernel
private theorem chunkB1248_32 : within goodB 1248 32 = true := joinChunks goodB 1248 16 16 chunkB1248_16 chunkB1264_16
private theorem chunkB1216_64 : within goodB 1216 64 = true := joinChunks goodB 1216 32 32 chunkB1216_32 chunkB1248_32
private theorem chunkB1152_128 : within goodB 1152 128 = true := joinChunks goodB 1152 64 64 chunkB1152_64 chunkB1216_64
private theorem chunkB1024_256 : within goodB 1024 256 = true := joinChunks goodB 1024 128 128 chunkB1024_128 chunkB1152_128
private theorem chunkB1280_16 : within goodB 1280 16 = true := by decide +kernel
private theorem chunkB1296_16 : within goodB 1296 16 = true := by decide +kernel
private theorem chunkB1280_32 : within goodB 1280 32 = true := joinChunks goodB 1280 16 16 chunkB1280_16 chunkB1296_16
private theorem chunkB1312_16 : within goodB 1312 16 = true := by decide +kernel
private theorem chunkB1328_16 : within goodB 1328 16 = true := by decide +kernel
private theorem chunkB1312_32 : within goodB 1312 32 = true := joinChunks goodB 1312 16 16 chunkB1312_16 chunkB1328_16
private theorem chunkB1280_64 : within goodB 1280 64 = true := joinChunks goodB 1280 32 32 chunkB1280_32 chunkB1312_32
private theorem chunkB1344_16 : within goodB 1344 16 = true := by decide +kernel
private theorem chunkB1360_16 : within goodB 1360 16 = true := by decide +kernel
private theorem chunkB1344_32 : within goodB 1344 32 = true := joinChunks goodB 1344 16 16 chunkB1344_16 chunkB1360_16
private theorem chunkB1376_16 : within goodB 1376 16 = true := by decide +kernel
private theorem chunkB1392_16 : within goodB 1392 16 = true := by decide +kernel
private theorem chunkB1376_32 : within goodB 1376 32 = true := joinChunks goodB 1376 16 16 chunkB1376_16 chunkB1392_16
private theorem chunkB1344_64 : within goodB 1344 64 = true := joinChunks goodB 1344 32 32 chunkB1344_32 chunkB1376_32
private theorem chunkB1280_128 : within goodB 1280 128 = true := joinChunks goodB 1280 64 64 chunkB1280_64 chunkB1344_64
private theorem chunkB1408_16 : within goodB 1408 16 = true := by decide +kernel
private theorem chunkB1424_16 : within goodB 1424 16 = true := by decide +kernel
private theorem chunkB1408_32 : within goodB 1408 32 = true := joinChunks goodB 1408 16 16 chunkB1408_16 chunkB1424_16
private theorem chunkB1440_16 : within goodB 1440 16 = true := by decide +kernel
private theorem chunkB1456_16 : within goodB 1456 16 = true := by decide +kernel
private theorem chunkB1440_32 : within goodB 1440 32 = true := joinChunks goodB 1440 16 16 chunkB1440_16 chunkB1456_16
private theorem chunkB1408_64 : within goodB 1408 64 = true := joinChunks goodB 1408 32 32 chunkB1408_32 chunkB1440_32
private theorem chunkB1472_16 : within goodB 1472 16 = true := by decide +kernel
private theorem chunkB1488_16 : within goodB 1488 16 = true := by decide +kernel
private theorem chunkB1472_32 : within goodB 1472 32 = true := joinChunks goodB 1472 16 16 chunkB1472_16 chunkB1488_16
private theorem chunkB1504_16 : within goodB 1504 16 = true := by decide +kernel
private theorem chunkB1520_16 : within goodB 1520 16 = true := by decide +kernel
private theorem chunkB1504_32 : within goodB 1504 32 = true := joinChunks goodB 1504 16 16 chunkB1504_16 chunkB1520_16
private theorem chunkB1472_64 : within goodB 1472 64 = true := joinChunks goodB 1472 32 32 chunkB1472_32 chunkB1504_32
private theorem chunkB1408_128 : within goodB 1408 128 = true := joinChunks goodB 1408 64 64 chunkB1408_64 chunkB1472_64
private theorem chunkB1280_256 : within goodB 1280 256 = true := joinChunks goodB 1280 128 128 chunkB1280_128 chunkB1408_128
private theorem chunkB1024_512 : within goodB 1024 512 = true := joinChunks goodB 1024 256 256 chunkB1024_256 chunkB1280_256
private theorem chunkB1536_16 : within goodB 1536 16 = true := by decide +kernel
private theorem chunkB1552_16 : within goodB 1552 16 = true := by decide +kernel
private theorem chunkB1536_32 : within goodB 1536 32 = true := joinChunks goodB 1536 16 16 chunkB1536_16 chunkB1552_16
private theorem chunkB1568_16 : within goodB 1568 16 = true := by decide +kernel
private theorem chunkB1584_16 : within goodB 1584 16 = true := by decide +kernel
private theorem chunkB1568_32 : within goodB 1568 32 = true := joinChunks goodB 1568 16 16 chunkB1568_16 chunkB1584_16
private theorem chunkB1536_64 : within goodB 1536 64 = true := joinChunks goodB 1536 32 32 chunkB1536_32 chunkB1568_32
private theorem chunkB1600_16 : within goodB 1600 16 = true := by decide +kernel
private theorem chunkB1616_16 : within goodB 1616 16 = true := by decide +kernel
private theorem chunkB1600_32 : within goodB 1600 32 = true := joinChunks goodB 1600 16 16 chunkB1600_16 chunkB1616_16
private theorem chunkB1632_16 : within goodB 1632 16 = true := by decide +kernel
private theorem chunkB1648_16 : within goodB 1648 16 = true := by decide +kernel
private theorem chunkB1632_32 : within goodB 1632 32 = true := joinChunks goodB 1632 16 16 chunkB1632_16 chunkB1648_16
private theorem chunkB1600_64 : within goodB 1600 64 = true := joinChunks goodB 1600 32 32 chunkB1600_32 chunkB1632_32
private theorem chunkB1536_128 : within goodB 1536 128 = true := joinChunks goodB 1536 64 64 chunkB1536_64 chunkB1600_64
private theorem chunkB1664_16 : within goodB 1664 16 = true := by decide +kernel
private theorem chunkB1680_16 : within goodB 1680 16 = true := by decide +kernel
private theorem chunkB1664_32 : within goodB 1664 32 = true := joinChunks goodB 1664 16 16 chunkB1664_16 chunkB1680_16
private theorem chunkB1696_16 : within goodB 1696 16 = true := by decide +kernel
private theorem chunkB1712_16 : within goodB 1712 16 = true := by decide +kernel
private theorem chunkB1696_32 : within goodB 1696 32 = true := joinChunks goodB 1696 16 16 chunkB1696_16 chunkB1712_16
private theorem chunkB1664_64 : within goodB 1664 64 = true := joinChunks goodB 1664 32 32 chunkB1664_32 chunkB1696_32
private theorem chunkB1728_16 : within goodB 1728 16 = true := by decide +kernel
private theorem chunkB1744_16 : within goodB 1744 16 = true := by decide +kernel
private theorem chunkB1728_32 : within goodB 1728 32 = true := joinChunks goodB 1728 16 16 chunkB1728_16 chunkB1744_16
private theorem chunkB1760_16 : within goodB 1760 16 = true := by decide +kernel
private theorem chunkB1776_16 : within goodB 1776 16 = true := by decide +kernel
private theorem chunkB1760_32 : within goodB 1760 32 = true := joinChunks goodB 1760 16 16 chunkB1760_16 chunkB1776_16
private theorem chunkB1728_64 : within goodB 1728 64 = true := joinChunks goodB 1728 32 32 chunkB1728_32 chunkB1760_32
private theorem chunkB1664_128 : within goodB 1664 128 = true := joinChunks goodB 1664 64 64 chunkB1664_64 chunkB1728_64
private theorem chunkB1536_256 : within goodB 1536 256 = true := joinChunks goodB 1536 128 128 chunkB1536_128 chunkB1664_128
private theorem chunkB1792_16 : within goodB 1792 16 = true := by decide +kernel
private theorem chunkB1808_16 : within goodB 1808 16 = true := by decide +kernel
private theorem chunkB1792_32 : within goodB 1792 32 = true := joinChunks goodB 1792 16 16 chunkB1792_16 chunkB1808_16
private theorem chunkB1824_16 : within goodB 1824 16 = true := by decide +kernel
private theorem chunkB1840_16 : within goodB 1840 16 = true := by decide +kernel
private theorem chunkB1824_32 : within goodB 1824 32 = true := joinChunks goodB 1824 16 16 chunkB1824_16 chunkB1840_16
private theorem chunkB1792_64 : within goodB 1792 64 = true := joinChunks goodB 1792 32 32 chunkB1792_32 chunkB1824_32
private theorem chunkB1856_16 : within goodB 1856 16 = true := by decide +kernel
private theorem chunkB1872_16 : within goodB 1872 16 = true := by decide +kernel
private theorem chunkB1856_32 : within goodB 1856 32 = true := joinChunks goodB 1856 16 16 chunkB1856_16 chunkB1872_16
private theorem chunkB1888_16 : within goodB 1888 16 = true := by decide +kernel
private theorem chunkB1904_16 : within goodB 1904 16 = true := by decide +kernel
private theorem chunkB1888_32 : within goodB 1888 32 = true := joinChunks goodB 1888 16 16 chunkB1888_16 chunkB1904_16
private theorem chunkB1856_64 : within goodB 1856 64 = true := joinChunks goodB 1856 32 32 chunkB1856_32 chunkB1888_32
private theorem chunkB1792_128 : within goodB 1792 128 = true := joinChunks goodB 1792 64 64 chunkB1792_64 chunkB1856_64
private theorem chunkB1920_16 : within goodB 1920 16 = true := by decide +kernel
private theorem chunkB1936_16 : within goodB 1936 16 = true := by decide +kernel
private theorem chunkB1920_32 : within goodB 1920 32 = true := joinChunks goodB 1920 16 16 chunkB1920_16 chunkB1936_16
private theorem chunkB1952_16 : within goodB 1952 16 = true := by decide +kernel
private theorem chunkB1968_16 : within goodB 1968 16 = true := by decide +kernel
private theorem chunkB1952_32 : within goodB 1952 32 = true := joinChunks goodB 1952 16 16 chunkB1952_16 chunkB1968_16
private theorem chunkB1920_64 : within goodB 1920 64 = true := joinChunks goodB 1920 32 32 chunkB1920_32 chunkB1952_32
private theorem chunkB1984_16 : within goodB 1984 16 = true := by decide +kernel
private theorem chunkB2000_16 : within goodB 2000 16 = true := by decide +kernel
private theorem chunkB1984_32 : within goodB 1984 32 = true := joinChunks goodB 1984 16 16 chunkB1984_16 chunkB2000_16
private theorem chunkB2016_16 : within goodB 2016 16 = true := by decide +kernel
private theorem chunkB2032_16 : within goodB 2032 16 = true := by decide +kernel
private theorem chunkB2016_32 : within goodB 2016 32 = true := joinChunks goodB 2016 16 16 chunkB2016_16 chunkB2032_16
private theorem chunkB1984_64 : within goodB 1984 64 = true := joinChunks goodB 1984 32 32 chunkB1984_32 chunkB2016_32
private theorem chunkB1920_128 : within goodB 1920 128 = true := joinChunks goodB 1920 64 64 chunkB1920_64 chunkB1984_64
private theorem chunkB1792_256 : within goodB 1792 256 = true := joinChunks goodB 1792 128 128 chunkB1792_128 chunkB1920_128
private theorem chunkB1536_512 : within goodB 1536 512 = true := joinChunks goodB 1536 256 256 chunkB1536_256 chunkB1792_256
private theorem chunkB1024_1024 : within goodB 1024 1024 = true := joinChunks goodB 1024 512 512 chunkB1024_512 chunkB1536_512
private theorem chunkB0_2048 : within goodB 0 2048 = true := joinChunks goodB 0 1024 1024 chunkB0_1024 chunkB1024_1024

/-- Instruction-level agreement for all 2,048 phase B (salt, tags, permutation, feed-forward) slots in every tile. -/
theorem phaseB_verified (slot : Fin 2048) : goodB slot.val = true :=
  by simpa only [Nat.zero_add] using insideChunk goodB 0 2048 slot.val chunkB0_2048 slot.isLt

end CommitGolfCandidate.Reconstruction.LeafCode
